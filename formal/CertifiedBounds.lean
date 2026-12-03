/- Finite real inequalities used by the analytic delay proofs. -/
import Mathlib.Tactic

open scoped BigOperators

namespace TameDelay

/-- Completing squares bounds the active filter defect under the second input. -/
theorem activeDefectBound (r w e : ℝ) (he : 0 ≤ e) :
    e * (-(1 / 16 : ℝ) + |w| + 2 * |r| * |w|) ≤
      r ^ 2 / 32 + (4 * e + 32 * e ^ 2) * w ^ 2 := by
  have hw : -(1 / 16 : ℝ) + |w| ≤ 4 * w ^ 2 := by
    have h := sq_nonneg (2 * |w| - 1 / 4)
    nlinarith only [h, sq_abs w]
  have hm : 2 * e * |r| * |w| ≤ r ^ 2 / 32 + 32 * e ^ 2 * w ^ 2 := by
    have h := sq_nonneg (|r| - 32 * e * |w|)
    rw [sub_sq, mul_pow, mul_pow, sq_abs, sq_abs] at h
    nlinarith only [h]
  calc
    _ = e * (-(1 / 16 : ℝ) + |w|) + 2 * e * |r| * |w| := by ring
    _ ≤ e * (4 * w ^ 2) + (r ^ 2 / 32 + 32 * e ^ 2 * w ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left hw he) hm
    _ = _ := by ring

/-- A newly entering branch blends the two first-order rate estimates. -/
theorem enteringBranchBlend (current retained upper fraction : ℝ)
    (h0 : 0 ≤ fraction) (h1 : fraction ≤ 1)
    (hc : current ≤ upper) (hr : retained ≤ upper) :
    fraction * current + (1 - fraction) * retained ≤ upper := by
  calc
    _ ≤ fraction * upper + (1 - fraction) * upper :=
      add_le_add (mul_le_mul_of_nonneg_left hc h0)
        (mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr h1))
    _ = _ := by ring

/-- The aggregate common-interval and input budgets contradict the restarted energy bound. -/
theorem commonIntervalContradiction (n : ℕ)
    (stateCost inputCost : Fin n → ℝ)
    (tau amin amax c2 c3 c4 budget : ℝ)
    (hc3 : 0 ≤ c3) (hc4 : 0 ≤ c4)
    (hstate : ∀ i, tau * amin ^ 2 / 72 ≤ stateCost i)
    (hinput : ∑ i, inputCost i ≤ budget)
    (hgap : 4 * c2 * amax ^ 2 + c4 * budget < c3 * (n * tau * amin ^ 2 / 72)) :
    ¬ c3 * (∑ i, stateCost i) ≤ 4 * c2 * amax ^ 2 + c4 * (∑ i, inputCost i) := by
  have hs : (n : ℝ) * tau * amin ^ 2 / 72 ≤ ∑ i, stateCost i := by
    calc
      _ = ∑ _ : Fin n, tau * amin ^ 2 / 72 := by
        simp
        ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => hstate i
  intro hEnergy
  have hUpper := add_le_add (le_rfl : 4 * c2 * amax ^ 2 ≤ 4 * c2 * amax ^ 2)
    (mul_le_mul_of_nonneg_left hinput hc4)
  exact (not_le_of_gt hgap) ((mul_le_mul_of_nonneg_left hs hc3).trans
    (hEnergy.trans hUpper))

/-- Iteration of a nonnegative geometric factor with arbitrary forcing terms. -/
theorem geometricEnergyRecurrence (energy forcing : ℕ → ℝ) (q : ℝ)
    (hq : 0 ≤ q) (hstep : ∀ i, energy (i + 1) ≤ q * energy i + forcing i) (n : ℕ) :
    energy n ≤ q ^ n * energy 0 +
      ∑ i ∈ Finset.range n, q ^ (n - 1 - i) * forcing i := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ ≤ q * energy n + forcing n := hstep n
      _ ≤ q * (q ^ n * energy 0 +
          ∑ i ∈ Finset.range n, q ^ (n - 1 - i) * forcing i) + forcing n :=
        add_le_add (mul_le_mul_of_nonneg_left ih hq) le_rfl
      _ = _ := by
        have hsum :
            q * (∑ i ∈ Finset.range n, q ^ (n - 1 - i) * forcing i) =
              ∑ i ∈ Finset.range n, q ^ (n - i) * forcing i := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          have hlt := Finset.mem_range.mp hi
          have he : n - i = (n - 1 - i) + 1 := by omega
          calc
            _ = (q * q ^ (n - 1 - i)) * forcing i := by ring
            _ = _ := by rw [he, pow_succ']
        rw [mul_add, hsum, Finset.sum_range_succ]
        simp only [Nat.succ_sub_one, Nat.sub_self, pow_zero, one_mul, pow_succ']
        ring

#print axioms activeDefectBound
#print axioms enteringBranchBlend
#print axioms commonIntervalContradiction
#print axioms geometricEnergyRecurrence

end TameDelay
