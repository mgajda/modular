# ===----------------------------------------------------------------------=== #
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# ===----------------------------------------------------------------------=== #

# ===----------------------------------------------------------------------=== #
# Tests for the generic-data patch module (std/generic_data.mojo).
# Mirrors the law set proved in proofs/Union.agda and tested in the Haskell,
# Rust, Java, and Go ports of the paper's artifact.
# ===----------------------------------------------------------------------=== #

"""Law tests for the generic-data HKD-at-Opt overlay.

Run:  mojo run -I Mojo/stdlib/std Mojo/stdlib/test/test_generic_data.mojo
"""

from std.testing import TestSuite, assert_equal, assert_false, assert_true
from std.generic_data import Opt, complete, is_complete, lift, merge


# ===----------------------------------------------------------------------=== #
# The example pair: a Config record and its all-optional companion
# ===----------------------------------------------------------------------=== #


struct Config(Deinitable, ImplicitlyCopyable):
    var host: String
    var port: Int
    var verbose: Bool

    def __init__(out self, host: String, port: Int, verbose: Bool):
        self.host = host
        self.port = port
        self.verbose = verbose

    def __init__(out self, *, copy: Self):
        self.host = copy.host
        self.port = copy.port
        self.verbose = copy.verbose


struct ConfigOverlay(Deinitable, ImplicitlyCopyable):
    var host: Opt[String]
    var port: Opt[Int]
    var verbose: Opt[Bool]

    def __init__(
        out self, host: Opt[String], port: Opt[Int], verbose: Opt[Bool]
    ):
        self.host = host
        self.port = port
        self.verbose = verbose

    def __init__(out self, *, copy: Self):
        self.host = copy.host
        self.port = copy.port
        self.verbose = copy.verbose


def sample() -> Config:
    return Config("localhost", 8080, False)


def empty_overlay() -> ConfigOverlay:
    var o = ConfigOverlay(
        Opt[String](False, ""), Opt[Int](False, 0), Opt[Bool](False, False)
    )
    return o^


def to_overlay(c: Config) -> ConfigOverlay:
    var o = empty_overlay()
    lift[Config, ConfigOverlay](c, o)
    return o^


def complete_overlay(o: ConfigOverlay) -> Opt[Config]:
    var b = Config("", 0, False)
    if complete[Config, ConfigOverlay](o, b):
        var full = Opt[Config](True, b)
        return full^
    var none = Opt[Config](False, Config("", 0, False))
    return none^


def same_config(a: Config, b: Config) -> Bool:
    return (
        (a.host == b.host) and (a.port == b.port) and (a.verbose == b.verbose)
    )


# ===----------------------------------------------------------------------=== #
# Shape and basic behaviour
# ===----------------------------------------------------------------------=== #


def test_pair_shape_accepted() raises:
    # A compile-time check; if this file compiles, the pair is well-formed.
    comptime assert (
        reflect[Config].field_count() == reflect[ConfigOverlay].field_count()
    )


def test_lift_makes_every_field_present() raises:
    var o = empty_overlay()
    assert_false(is_complete[Config, ConfigOverlay](o))
    lift[Config, ConfigOverlay](sample(), o)
    assert_true(is_complete[Config, ConfigOverlay](o))


# ===----------------------------------------------------------------------=== #
# The eight canonical overlay laws (proofs/Union.agda)
# ===----------------------------------------------------------------------=== #


def test_roundtrip() raises:
    """L1: to_overlay then complete is the identity."""
    var c = sample()
    var got = complete_overlay(to_overlay(c))
    assert_true(got)
    assert_true(same_config(got.value, c))


def test_empty_does_not_complete() raises:
    """L2: the empty overlay does not complete."""
    assert_false(complete_overlay(empty_overlay()))


def test_partial_does_not_complete() raises:
    """Extra: a partial overlay (any field absent) does not complete."""
    var o = to_overlay(sample())
    o.port = Opt[Int](False, 0)
    assert_false(complete_overlay(o))


def test_empty_left_identity() raises:
    """L3: the empty overlay is a left identity of merge."""
    var out = empty_overlay()
    merge[Config, ConfigOverlay](empty_overlay(), to_overlay(sample()), out)
    var got = complete_overlay(out)
    assert_true(got)
    assert_equal(got.value.port, 8080)


def test_empty_right_identity() raises:
    """L4: the empty overlay is a right identity of merge."""
    var out = empty_overlay()
    merge[Config, ConfigOverlay](to_overlay(sample()), empty_overlay(), out)
    var got = complete_overlay(out)
    assert_true(got)
    assert_equal(got.value.host, "localhost")


def test_merge_associative() raises:
    """L5: merge is associative."""
    var a = to_overlay(Config("a", 1, True))
    var b = to_overlay(sample())
    b.port = Opt[Int](False, 0)
    var c = empty_overlay()
    c.host = Opt[String]("override")

    var mid = empty_overlay()
    var left = empty_overlay()
    merge[Config, ConfigOverlay](a, b, mid)
    merge[Config, ConfigOverlay](mid, c, left)

    var bc = empty_overlay()
    var right = empty_overlay()
    merge[Config, ConfigOverlay](b, c, bc)
    merge[Config, ConfigOverlay](a, bc, right)

    var lb = Config("", 0, False)
    var rb = Config("", 0, False)
    assert_true(complete[Config, ConfigOverlay](left, lb))
    assert_true(complete[Config, ConfigOverlay](right, rb))
    assert_true(same_config(lb, rb))


def test_merge_idempotent() raises:
    """L6: merge is idempotent."""
    var o = to_overlay(sample())
    var out = empty_overlay()
    merge[Config, ConfigOverlay](o, o, out)
    var got = complete_overlay(out)
    assert_true(got)
    assert_equal(got.value.port, 8080)


def test_merge_right_biased() raises:
    """L8: the bias direction — the right operand wins."""
    var over = empty_overlay()
    over.port = Opt[Int](9090)
    var out = empty_overlay()
    merge[Config, ConfigOverlay](to_overlay(sample()), over, out)
    var got = complete_overlay(out)
    assert_true(got)
    assert_equal(got.value.port, 9090)
    assert_equal(got.value.host, "localhost")


def test_completion_is_section() raises:
    """L7: completion is a section of to_overlay (the converse round-trip)."""
    var o = to_overlay(sample())
    var got = complete_overlay(o)
    assert_true(got)
    var again = complete_overlay(to_overlay(got.value))
    assert_true(again)
    assert_equal(again.value.port, got.value.port)
    assert_equal(again.value.host, got.value.host)


def test_merge_partial_partial_stays_incomplete() raises:
    """Disjoint partial overlays do not complete under merge."""
    var p1 = empty_overlay()
    p1.host = Opt[String]("h")
    var p2 = empty_overlay()
    p2.port = Opt[Int](1)
    var out = empty_overlay()
    merge[Config, ConfigOverlay](p1, p2, out)
    assert_false(complete_overlay(out))
    assert_true(out.host)
    assert_true(out.port)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
