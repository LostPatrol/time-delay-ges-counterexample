/- Algebraic consequences of the retained and entering Driver-branch bounds. -/
import CertifiedBounds
import Mathlib.Analysis.Real.Sqrt

namespace TameDelay

/-- Combine the storage, filter state, and sliding-maximum rates. -/
theorem driverRateFromBranchRates (p r w₁ w₂ L e mainRate filterRate slidingRate : ℝ)
    (hL : 1 ≤ L) (he₀ : 0 ≤ e) (he₃ : e ≤ 3)
    (hmain : mainRate ≤ -p^2/2 + r^2/32 +
       20000*L^2*w₁^2 + (4*e + 32*e^2)*w₂^2)
    (hfilter : filterRate ≤ -r^2/2 + p^2 + 2*w₂^2)
    (hsliding : slidingRate ≤ p^2 + 2*w₂^2) :
    mainRate + (filterRate + slidingRate)/8 ≤
      -(p^2 + r^2)/32 + 20000*L^2*(w₁^2 + w₂^2) := by
  have heSq : e^2 ≤ 9 := by nlinarith [mul_nonneg he₀ (sub_nonneg.mpr he₃)]
  have hLSq : 1 ≤ L^2 := by nlinarith [sq_nonneg (L-1)]
  have hcoeff : 4*e + 32*e^2 + 1/2 ≤ 20000*L^2 := by linarith
  have hw := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg w₂)
  nlinarith only [hmain, hfilter, hsliding, hw, sq_nonneg p]

/-- The exact smoothed positive part used in the excitation guard is nonnegative. -/
private theorem smoothPositiveNonneg (j delta : ℝ) :
    0 ≤ (j + Real.sqrt (j^2 + delta^2))/2 := by
  have h : -j ≤ Real.sqrt (j^2 + delta^2) := by
    calc
      -j ≤ |j| := by simpa using (le_abs_self (-j))
      _ = Real.sqrt (j^2) := (Real.sqrt_sq_eq_abs j).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg delta])
  linarith

/-- The buffered guard is disabled at the threshold used in the peak-rate theorem. -/
theorem recordGuardBound (p prior C e delta j g kNow kOld : ℝ)
    (he : 0 ≤ e) (hg : g ≤ prior^2/2) (hk : kNow ≤ C) (hOld : 0 ≤ kOld)
    (hRecord : prior^2 + 2*(C - e*delta) ≤ p^2) :
    g + kNow - kOld - p^2/2 - e*((j + Real.sqrt (j^2 + delta^2))/2) - e*delta ≤ 0 := by
  linarith [mul_nonneg he (smoothPositiveNonneg j delta)]

/-- The squared record grows by at most the guard allowance on each delay step. -/
theorem recordGrowthFromDelaySteps (record : ℕ → ℝ) (cap allowance : ℝ)
    (hAllowance : 0 ≤ allowance)
    (hStep : ∀ n, record (n + 1) ≤ max (record n + allowance) cap) (n : ℕ) :
    record n ≤ max (record 0) cap + (n : ℝ) * allowance := by
  have hcap : cap ≤ max (record 0) cap := le_max_right _ _
  induction n with
  | zero => simp
  | succ n ih =>
    apply (hStep n).trans
    apply max_le
    · push_cast
      linarith
    · exact hcap.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hAllowance))

#print axioms driverRateFromBranchRates
#print axioms recordGuardBound
#print axioms recordGrowthFromDelaySteps

end TameDelay
