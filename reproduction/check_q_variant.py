"""Check the prescribed-q semialgebraic parameter recipe using exact fractions."""

from fractions import Fraction
from math import ceil


def check_exponent(q: Fraction) -> None:
    """Evaluate the sufficient margins for one rational gain exponent."""
    # Choose the damping power strictly between 3 and min(5, q + 1).
    degree = (3 + min(Fraction(5), q + 1)) / 2
    damping = max(Fraction(4), 1 / (degree - 3)) + 1
    growth = 1 + 4 * damping
    assert 3 < degree < min(5, q + 1)
    assert Fraction(1) / (damping * (degree - 3)) < 1
    assert q - degree + 1 > 0

    # Select integer gains from the bounds in the manuscript appendix.
    seed_margin = 10_000 + growth * 11**5 + 10**6
    input_bound = ceil(seed_margin) + 1
    descent_bound = growth + Fraction(input_bound, 100**5)
    window_denominator = max(128, ceil(descent_bound) + 1)
    activation_gain = 256 * window_denominator
    response_margin = 128 * max(
        1 + growth / 200**2,
        4 * window_denominator + 32 * growth / 100**2,
    )
    gain = ceil(max(growth * 100**5 + 400 * 10**6, response_margin)) + 1

    assert input_bound > seed_margin
    assert window_denominator > descent_bound
    assert Fraction(1, 5) + Fraction(10, input_bound) < Fraction(1, 4)
    assert Fraction(100**2 + 2, window_denominator * 100**6) < Fraction(2, 5)
    assert Fraction(64, activation_gain) <= Fraction(1, 4 * window_denominator)
    assert gain - growth * 100**5 > 400 * 10**6
    assert Fraction(gain, 128) - growth / 200**2 > 1
    assert Fraction(gain, 128) - 32 * growth / 100**2 > 4 * window_denominator
    print(f"PASS q={q}, degree={degree}, input={input_bound}, K={gain}")


if __name__ == "__main__":
    # Cover the q→2 threshold, both branches of min(5,q+1), and large q.
    for exponent in (Fraction("2.000001"), Fraction("2.01"), Fraction(3), Fraction(4), Fraction(50)):
        check_exponent(exponent)
    print("Exact sample margins only. The trajectory and arbitrary-q proof are analytic.")
