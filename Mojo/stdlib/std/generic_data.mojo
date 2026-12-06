# ===----------------------------------------------------------------------=== #
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# ===----------------------------------------------------------------------=== #

# ===----------------------------------------------------------------------=== #
# Generic data transforms over static structs:
# the HKD-at-Opt overlay, right-biased merge, and completion.
# A drop-in module for the Mojo standard library (patch for /Mojo/stdlib):
# place under Mojo/stdlib/std/ in the modular/modular tree.
# ===----------------------------------------------------------------------=== #

"""
Generic structure transforms: the `Opt` optional, the HKD-at-`Opt` overlay
lift, right-biased merge, and completion.

The transform pair studied in *Computing related datatypes from a datatype's
structure* : a datatype's structure is a transformable object. `lift`
maps every field of a struct into an all-optional companion (HKD at `Opt`),
`merge` is the right-biased field union of two overlays, and `complete`
recovers the source value when every field is present.

The operations are fully generic: they work for ANY struct pair `(Base,
Overlay)` whose fields correspond positionally and by name, and whose
overlay fields are exactly `Opt` of the matching base field types. Field
correspondence is checked at compile time (`comptime assert`), so a
mismatched pair fails to compile naming the offending field rather than
misbehaving at runtime.

This is the *structural* layer of the transform algebra: the companion type
must be declared by hand (Mojo cannot mint struct types at compile time).
What the patch genericises is everything AROUND the type: lifting, merging,
and completion are written once and work for every struct pair.

Why a patch-local `Opt` instead of stdlib `Optional`: the generic
operations drive the overlay's fields through compile-time reflection
(`reflect[...].field_ref`), and in Mojo 1.2.0 a reflected field type is an
opaque spelling — trait conformance and method lookup do not see through
it. A two-field struct (`present: Bool`, `value: T`) can be read and
written entirely through reflection, which is what the generic operations
below do. `Opt` carries the same Maybe semantics as `Optional` (empty,
full, right-biased merge).

Supported field types: `ImplicitlyCopyable` and `Deinitable` (this covers
`Int`, `Float64`, `Bool`, `String`, and user structs with derived value
semantics). Fields that are `Movable`-only are rejected at compile time
with the offending index, because 1.2.0 cannot transfer values through
reflected field references.

Usage:

    from generic_data import Opt, lift, merge, complete, is_complete

    struct Config:
        var host: String
        var port: Int
        def __init__(out self, host: String, port: Int):
            self.host = host
            self.port = port

    struct ConfigOverlay:
        var host: Opt[String]
        var port: Opt[Int]
        def __init__(out self, host: Opt[String], port: Opt[Int]):
            self.host = host
            self.port = port

    var c = Config("localhost", 8080)
    var o = ConfigOverlay(Opt[String](), Opt[Int]())
    lift(c, o)                     # every field now present
    var out = ConfigOverlay(Opt[String](), Opt[Int]())
    merge[Config, ConfigOverlay](o, other_overlay, out)
    var b = Config("", 0)
    if complete[Config, ConfigOverlay](o, b):
        print(b.host)              # recovered value
"""


# ===----------------------------------------------------------------------=== #
# Opt: a reflection-friendly optional with plain fields
# ===----------------------------------------------------------------------=== #


struct Opt[T: ImplicitlyCopyable & Deinitable](Boolable, ImplicitlyCopyable):
    """A minimal optional with reflection-friendly storage.

    The two-field layout (`present`, `value`) is what makes the generic
    transforms below possible: every field is reachable through
    `reflect[Opt[T]].field_ref` without any method dispatch, which a
    reflected spelling does not support in Mojo 1.2.0.
    """

    var present: Bool
    var value: Self.T

    def __init__(out self, value: Self.T):
        self.present = True
        self.value = value

    def __init__(out self, present: Bool, value: Self.T):
        self.present = present
        self.value = value

    def __init__(out self, *, copy: Self):
        self.present = copy.present
        self.value = copy.value

    def __bool__(self) -> Bool:
        return self.present


# ===----------------------------------------------------------------------=== #
# Per-field helpers (one compile-time specialization per field index)
# ===----------------------------------------------------------------------=== #


def _wrap[T: ImplicitlyCopyable & Deinitable](value: T) -> Opt[T]:
    """Build a full `Opt` — the constructor that works generically."""
    var o = Opt[T](True, value)
    return o^


def _check_field[B: AnyType, O: AnyType, i: Int]():
    """Compile-time shape check for field `i` of a (Base, Overlay) pair.

    Errors at compile time when the field counts, names, or Opt shape do
    not correspond. No runtime work.
    """
    comptime assert (
        reflect[B].field_count() == reflect[O].field_count()
    ), "generic-data: struct pair field counts differ"
    comptime assert (
        reflect[B].field_names()[i] == reflect[O].field_names()[i]
    ), "generic-data: field names differ at index " + String(i)
    comptime ft = reflect[B].field_at[i].T
    comptime ot = reflect[O].field_at[i].T
    comptime if conforms_to(ft, ImplicitlyCopyable):
        comptime if conforms_to(ft, Deinitable):
            comptime assert ot == Opt[ft], (
                "generic-data: overlay field at index "
                + String(i)
                + " is not Opt of the base field type"
            )


def _lift_field[B: AnyType, O: AnyType, i: Int](base: B, mut o: O):
    """Field `i` of lift: `o[i] = Opt(base[i])` (present)."""
    _check_field[B, O, i]()
    comptime ft = reflect[B].field_at[i].T
    comptime ot = reflect[O].field_at[i].T
    comptime if conforms_to(ft, ImplicitlyCopyable):
        comptime if conforms_to(ft, Deinitable):
            comptime if conforms_to(ot, ImplicitlyCopyable):
                comptime if conforms_to(ot, Deinitable):
                    var v: ft = reflect[B].field_ref[i](base)
                    reflect[O].field_ref[i](o) = rebind[ot](_wrap[ft](v))


def _present_field[B: AnyType, O: AnyType, i: Int](o: O) -> Bool:
    """Field `i` of is_complete: is `o[i]` present?"""
    comptime ot = reflect[O].field_at[i].T
    comptime pt = reflect[ot].field_at[0].T
    comptime if conforms_to(pt, ImplicitlyCopyable):
        comptime if conforms_to(pt, Deinitable):
            ref slot = reflect[O].field_ref[i](o)
            var p: pt = reflect[ot].field_ref[0](slot)
            var pb: Bool = rebind[Bool](p)
            return pb
    return False


def _fill_field[B: AnyType, O: AnyType, i: Int](o: O, mut b: B):
    """Field `i` of complete: `b[i] = o[i].value` (call only when present)."""
    _check_field[B, O, i]()
    comptime ft = reflect[B].field_at[i].T
    comptime ot = reflect[O].field_at[i].T
    comptime vt = reflect[ot].field_at[1].T
    comptime pt = reflect[ot].field_at[0].T
    comptime assert vt == ft
    comptime if conforms_to(ft, ImplicitlyCopyable):
        comptime if conforms_to(ft, Deinitable):
            comptime if conforms_to(vt, ImplicitlyCopyable):
                comptime if conforms_to(vt, Deinitable):
                    ref oslot = reflect[O].field_ref[i](o)
                    var v0: vt = reflect[ot].field_ref[1](oslot)
                    var v: ft = rebind[ft](v0)
                    reflect[B].field_ref[i](b) = v


def _merge_field[B: AnyType, O: AnyType, i: Int](lhs: O, rhs: O, mut o: O):
    """Field `i` of merge: right-biased — `rhs[i]` wins where present."""
    _check_field[B, O, i]()
    comptime ft = reflect[B].field_at[i].T
    comptime ot = reflect[O].field_at[i].T
    comptime vt = reflect[ot].field_at[1].T
    comptime pt = reflect[ot].field_at[0].T
    comptime assert vt == ft
    comptime if conforms_to(ft, ImplicitlyCopyable):
        comptime if conforms_to(ft, Deinitable):
            comptime if conforms_to(vt, ImplicitlyCopyable):
                comptime if conforms_to(vt, Deinitable):
                    comptime if conforms_to(ot, ImplicitlyCopyable):
                        comptime if conforms_to(ot, Deinitable):
                            comptime if conforms_to(pt, ImplicitlyCopyable):
                                comptime if conforms_to(pt, Deinitable):
                                    ref rslot = reflect[O].field_ref[i](rhs)
                                    var rp: pt = reflect[ot].field_ref[0](rslot)
                                    var rpb: Bool = rebind[Bool](rp)
                                    if rpb:
                                        var v0: vt = reflect[ot].field_ref[1](
                                            rslot
                                        )
                                        var v: ft = rebind[ft](v0)
                                        reflect[O].field_ref[i](o) = rebind[ot](
                                            _wrap[ft](v)
                                        )
                                    else:
                                        ref lslot = reflect[O].field_ref[i](lhs)
                                        var lp: pt = reflect[ot].field_ref[0](
                                            lslot
                                        )
                                        var lpb: Bool = rebind[Bool](lp)
                                        if lpb:
                                            var v0: vt = reflect[ot].field_ref[
                                                1
                                            ](lslot)
                                            var v: ft = rebind[ft](v0)
                                            reflect[O].field_ref[i](o) = rebind[
                                                ot
                                            ](_wrap[ft](v))


# ===----------------------------------------------------------------------=== #
# Generic operations
# ===----------------------------------------------------------------------=== #


def lift[B: AnyType, O: AnyType](base: B, mut o: O):
    """Lift a struct into its all-optional companion (HKD at `Opt`).

    Writes `o[i] = Opt(base[i])` for every field. `o` must be an
    initialized overlay (any state; every field is overwritten).
    """
    comptime for i in range(reflect[B].field_count()):
        _lift_field[B, O, i](base, o)


def merge[B: AnyType, O: AnyType](lhs: O, rhs: O, mut o: O):
    """Right-biased pointwise union of two overlays into `o`.

    `o[i] = rhs[i]` where `rhs[i]` is present, else `lhs[i]`. This is the
    `merge` monoid operation (associative, idempotent, empty is the
    identity). The `Base` parameter exists only for the compile-time shape
    check; pass the same pair everywhere.
    """
    comptime for i in range(reflect[O].field_count()):
        _merge_field[B, O, i](lhs, rhs, o)


def is_complete[B: AnyType, O: AnyType](o: O) -> Bool:
    """True when every field of the overlay is present."""
    var ok = True
    comptime for i in range(reflect[O].field_count()):
        ok = _present_field[B, O, i](o) and ok
    return ok


def complete[B: AnyType, O: AnyType](o: O, mut b: B) -> Bool:
    """Recover the source value iff every overlay field is present.

    On success writes every field of `b` and returns True. On failure `b`
    is left untouched and False is returned — the empty (or partial)
    overlay has no source value, which is the value-level shadow of the
    type-level non-injectivity of the structural transform.
    """
    if not is_complete[B, O](o):
        return False
    comptime for i in range(reflect[B].field_count()):
        _fill_field[B, O, i](o, b)
    return True
