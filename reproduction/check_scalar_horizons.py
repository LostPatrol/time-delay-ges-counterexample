"""Reproduce all scalar half-contraction horizons with rational enclosures."""

from fractions import Fraction as Q
from math import isqrt


# Square-root brackets of width 10^-28 suffice for all floors in the table.
ROOT_SCALE = 10**28


def sqrt_bounds(value: Q) -> tuple[Q, Q]:
    """Return rational lower and upper bounds for a nonnegative square root."""
    scaled_square = value * ROOT_SCALE**2
    root = isqrt(scaled_square.numerator // scaled_square.denominator)
    return Q(root, ROOT_SCALE), Q(root + 1, ROOT_SCALE)


def exact_floor(lower: Q, upper: Q) -> int:
    """Return a floor only when both ends of the enclosure have that floor."""
    assert lower <= upper and lower // 1 == upper // 1, (lower, upper)
    return lower // 1


def verify_horizon(label: str, lower: Q, upper: Q, printed: str) -> None:
    """Check that the printed horizon is the upward rounding at its precision."""
    digits = len(printed.partition(".")[2])
    reported = Q(printed)
    unit = Q(1, 10**digits)
    assert reported - unit < lower <= upper <= reported, (label, lower, upper)
    print(f"{label:<43} {printed}")


def main() -> None:
    """Evaluate the old, revised, and drift-specific certificates at one tolerance."""
    # Storage coefficients for the polynomial at delay one with B=1.
    c1, c2, c3, c4 = Q(1, 2), Q(3, 4), Q(1, 4), Q(1)
    epsilon, eta, old_speed = Q(1, 64), Q(1, 32), Q(32)
    k2, b0 = c2 / c1, c4 / c1
    assert epsilon == eta / 2 and 64 * (1 + b0) * epsilon**2 <= 1
    budget_old = (c2 + c1 / 64) / c3
    budget = (c2 + c4 * epsilon**2 - c1 / 4) / c3
    assert budget == Q(2561, 1024)

    # The old symmetric face test used m=2k and a=1/(4k).
    m_lower, m_upper = sqrt_bounds(4 * k2)
    assert (4 * eta) ** 2 <= 1 / (16 * k2)
    assert (m_upper + eta) / 2 <= old_speed
    old_depth = 1 + exact_floor(2 * m_lower / eta, 2 * m_upper / eta)
    old_cost = min(eta**2 / 4, eta**3 / (4 * old_speed))
    old_blocks = 1 + budget_old // old_cost
    old_time = 2 + old_blocks * (4 * old_depth + 4)
    verify_horizon("Original dyadic certificate", old_time, old_time, "8035238522")

    # Use the smaller positive root for sqrt(h), capped at sqrt(tau/2).
    disc_lower, disc_upper = sqrt_bounds(epsilon**2 + 4 * old_speed * eta)
    h_lower = min(Q(1, 2), (2 * eta / (epsilon + disc_upper)) ** 2)
    h_upper = min(Q(1, 2), (2 * eta / (epsilon + disc_lower)) ** 2)
    cost_lower, cost_upper = 9 * eta**2 * h_lower, 9 * eta**2 * h_upper
    blocks = 1 + exact_floor(budget_old / cost_upper, budget_old / cost_lower)
    assert old_depth == 157 and blocks == 358_728
    crossing_time = 2 + blocks * (4 * old_depth + 4)
    verify_horizon("Amplitude and actual crossing duration", crossing_time, crossing_time, "226716098")
    verify_horizon(
        "Asymmetric margins", 2 + blocks * (1 + old_depth * (1 + 2 * h_lower)),
        2 + blocks * (1 + old_depth * (1 + 2 * h_upper)), "56787321.20",
    )

    # Check the sharper amplitude cap and the restart threshold by squaring.
    cap, small_history = Q(49, 40), Q(2039, 5000)
    assert cap**2 >= k2 + b0 * epsilon**2
    assert k2 * small_history**2 + b0 * epsilon**2 <= Q(1, 4)
    tighter_depth = 1 + (2 * cap) // eta
    tighter_blocks = 1 + exact_floor(budget / cost_upper, budget / cost_lower)
    assert tighter_depth == 79 and tighter_blocks == 295_974
    verify_horizon(
        "Amplitude cap and terminal debit",
        2 + tighter_blocks * (1 + tighter_depth * (1 + 2 * h_lower)),
        2 + tighter_blocks * (1 + tighter_depth * (1 + 2 * h_upper)), "23722881.86",
    )

    # Evaluate both instances of the general signed-rectangle estimate.
    state_lower, state_upper = sqrt_bounds(budget)
    for label, margin, width, alpha, speed, expected, printed in (
        ("Disjoint charges, old face parameters", eta, eta, 4 * eta, old_speed, (71, 249_766), "17983437.56"),
        ("Separately tuned signed-face parameters", Q(629, 10_000), Q(813, 10_000),
         Q(3449, 10_000), Q(0), (27, 1), "64.9931"),
    ):
        assert 0 < margin < small_history
        assert 0 < width < alpha <= small_history - margin
        # Test maximum outward speed for all radii on the dominant face.
        assert width + margin / 2 - alpha / 2 <= speed
        r_min = alpha - width
        crossing_charge = width * (alpha - width / 2)
        depth = 1 + 2 * ((cap - alpha) // margin)
        blocks = 1 + exact_floor(
            (speed * budget / r_min + epsilon * state_lower) / crossing_charge,
            (speed * budget / r_min + epsilon * state_upper) / crossing_charge,
        )
        assert (depth, blocks) == expected
        time = 1 + blocks * (depth + 1) + budget / r_min**2
        verify_horizon(label, time, time, printed)

    # Static signed rates act on both signs and use the same total input energy.
    caps = (cap, Q(3, 4), Q(1, 2))
    lower_levels = (Q(1499, 2000), Q(999, 2000))
    rates = []
    wait_sum = Q(0)
    for before, after, level in zip(caps, caps[1:], lower_levels):
        assert 0 < level < after < before
        rate = level + level**3 - before / 2
        assert rate > 0 and 4 * rate * (after - level) > epsilon**2
        rates.append(rate)
        wait_sum += (before - level) / rate
    coefficient = epsilon / min(rates)
    root_lower, root_upper = sqrt_bounds(coefficient**2 + 4 * wait_sum)
    verify_horizon(
        "Two symmetric signed drift bounds",
        2 + ((coefficient + root_lower) / 2) ** 2,
        2 + ((coefficient + root_upper) / 2) ** 2, "3.946",
    )

    # Series and Cauchy-Schwarz margins in the example-specific comparison.
    decay = Q(3, 10)
    assert decay + (1 + decay + decay**2 / (2 * (1 - decay))) / 2 < 1
    elapsed = Q(5, 2)
    exponent = decay * elapsed
    initial_bound = 1 / (1 + exponent + exponent**2 / 2 + exponent**3 / 6)
    assert 2 * decay >= Q(3, 4) ** 2
    assert initial_bound + Q(4, 3) * epsilon < Q(1, 2)
    verify_horizon("Exponential comparison", elapsed + 1, elapsed + 1, "3.5")
    print(f"PASS: all rows at epsilon={epsilon} and input energy <= R^2/4096.")


if __name__ == "__main__":
    main()
