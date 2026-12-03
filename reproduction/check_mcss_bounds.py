"""Exact example certificate and real-number margins for the MCSS theorems."""

from fractions import Fraction
from math import isqrt


def check_scalar_example() -> None:
    """Evaluate the dyadic certificate constants for F(x,y)=-x-x**3+y/2."""
    # The storage is x**2/2 + integral(history**2)/4 at delay one.
    c1, c2, c3, c4 = Fraction(1, 2), Fraction(3, 4), Fraction(1, 4), Fraction(1)
    gain_ratio = c2 / c1
    input_coefficient = c4 / c1
    band = Fraction(1, 32)
    speed = Fraction(32)
    # Here m=sqrt(6) and a=1/(2*sqrt(6)); use exactly proved rational bounds.
    assert Fraction(6) < Fraction(5, 2) ** 2
    assert (4 * band) ** 2 * 24 <= 1
    assert (Fraction(5, 2) + band) / 2 < speed
    # The outward terms -r and -R**2*r**3 are nonpositive on the face.
    block_budget = min(band**2 / 4, band**3 / (4 * speed))
    nesting_count = isqrt(6 * 64**2) + 1
    state_budget = (c2 + c1 / 64) / c3
    block_count = state_budget // block_budget + 1
    horizon = 2 + block_count * (4 * nesting_count + 4)
    tolerance = band / 2
    assert tolerance**2 <= 1 / (64 * (1 + input_coefficient))
    memory_gain = 16 * gain_ratio * (gain_ratio / tolerance**2 + input_coefficient)
    assert block_count * block_budget > state_budget
    assert speed * block_budget / band**2 + tolerance <= 3 * band / 4
    assert horizon == 8_035_238_522 and memory_gain == 147_504
    print(f"Scalar example: T={horizon}, epsilon={tolerance}, M={4*gain_ratio}, G={memory_gain}")


def check_peak_guard() -> None:
    """Check sample guard and filter margins with the elementary bounds 2 < e < 3."""
    guard_constant = Fraction(10_000)
    buffer = Fraction(1, 16)
    target_slope = Fraction("19999.6")
    slope_lower_bound = 2 * (guard_constant - 3 * buffer)
    half_gap_lower_bound = (slope_lower_bound - target_slope) / 2
    filter_offset, negative_bound = Fraction(10), Fraction(1)
    hold_rate = 16
    assert half_gap_lower_bound > 0
    assert 1 - filter_offset / 2 <= -negative_bound
    assert 3 * buffer**2 / (4 * negative_bound) <= half_gap_lower_bound / 4
    assert (filter_offset + 11) / 2**(hold_rate // 2) <= Fraction(1, 4)
    assert Fraction(1, 20) + Fraction(10, 2**23) + Fraction(1, 800) < Fraction(1, 10)
    print(f"Peak example: gamma={target_slope}, Z={filter_offset}, lambda={hold_rate}")


if __name__ == "__main__":
    check_scalar_example()
    check_peak_guard()
    print("PASS: exact examples and margins. The trajectory and feasibility proofs are analytic.")
