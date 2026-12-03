/- Conditional exponential-memory and gain theorems for the MCSS paper. -/
import CertifiedBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace TameDelay

/-- Obtain the one-step energy recurrence from the two available bounds. -/
theorem stepFromContraction (x y energy A b epsilon : ℝ)
    (hx : 0 ≤ x) (hEnergy : 0 ≤ energy) (hA : 0 ≤ A) (hb : 0 ≤ b)
    (heps : 0 < epsilon)
    (hRestart : y ≤ A * x + b * energy)
    (hSmall : energy ≤ epsilon ^ 2 * x → y ≤ x / 4) :
    y ≤ (1 / 4 : ℝ) * x + (A / epsilon ^ 2 + b) * energy := by
  have heps2 : 0 < epsilon ^ 2 := pow_pos heps 2
  by_cases small : energy ≤ epsilon ^ 2 * x
  · have hforcing : 0 ≤ (A / epsilon ^ 2 + b) * energy := by positivity
    linarith [hSmall small]
  · have hx' : x ≤ energy / epsilon ^ 2 :=
      (le_div_iff₀ heps2).2 (by simpa [mul_comm] using (le_of_not_ge small))
    have hprod := mul_le_mul_of_nonneg_left hx' hA
    calc
      y ≤ A * x + b * energy := hRestart
      _ ≤ A * (energy / epsilon ^ 2) + b * energy := add_le_add hprod le_rfl
      _ = (A / epsilon ^ 2 + b) * energy := by ring
      _ ≤ _ := by linarith

/-- The exponential kernel is the quarter-decay weight at integer grid offsets. -/
private theorem exactKernelAtGrid (T : ℝ) (hT : 0 < T) (n : ℕ) :
    Real.exp (-(Real.log 4 / T) * ((n : ℝ) * T)) = (1 / 4 : ℝ) ^ n := by
  have hx : -(Real.log 4 / T) * ((n : ℝ) * T) = (n : ℝ) * (-Real.log 4) := by
    field_simp
  rw [hx, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
  norm_num

/-- A ceiling on elapsed time gives a lower pointwise bound on the kernel. -/
private theorem kernelLower (T elapsed : ℝ) (hT : 0 < T) (n : ℕ)
    (htime : elapsed ≤ (n : ℝ) * T) :
    (1 / 4 : ℝ) ^ n ≤ Real.exp (-(Real.log 4 / T) * elapsed) := by
  have hrate : 0 ≤ Real.log 4 / T := div_nonneg (Real.log_nonneg (by norm_num)) hT.le
  rw [← exactKernelAtGrid T hT n]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left htime (neg_nonpos.mpr hrate))

/-- Convert small-input grid contraction and all-time restarts to the actual
continuous interval-integral memory inequality, with the paper's constants. -/
theorem exponentialMemoryFromContraction (energy density : ℝ → ℝ)
    (T A b epsilon : ℝ)
    (hT : 0 < T) (hA : 1 ≤ A) (hb : 0 ≤ b) (heps : 0 < epsilon)
    (henergy : ∀ t, 0 ≤ energy t)
    (hdensity : ∀ s, 0 ≤ density s)
    (hint : ∀ a b, IntervalIntegrable density volume a b)
    (hRestart : ∀ j : ℕ, ∀ t, (j : ℝ) * T ≤ t →
      energy t ≤ A * energy ((j : ℝ) * T) + b * ∫ s in (j : ℝ) * T..t, density s)
    (hSmall : ∀ j : ℕ,
      (∫ s in (j : ℝ) * T..((j + 1 : ℕ) : ℝ) * T, density s) ≤
        epsilon ^ 2 * energy ((j : ℝ) * T) →
      energy (((j + 1 : ℕ) : ℝ) * T) ≤ energy ((j : ℝ) * T) / 4)
    (t : ℝ) (ht : 0 ≤ t) :
    energy t ≤ (4 * A) * Real.exp (-(Real.log 4 / T) * t) * energy 0 +
      (16 * A * (A / epsilon ^ 2 + b)) *
        ∫ s in 0..t, Real.exp (-(Real.log 4 / T) * (t - s)) * density s := by
  let grid : ℕ → ℝ := fun j => (j : ℝ) * T
  let quarter : ℝ := 1 / 4
  let K : ℝ := A / epsilon ^ 2 + b
  let G : ℝ := 16 * A * K
  let kernel : ℝ → ℝ := fun s => Real.exp (-(Real.log 4 / T) * (t - s))
  let blockEnergy : ℕ → ℝ := fun j => ∫ s in (grid j)..(grid (j + 1)), density s
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hK : 0 ≤ K := add_nonneg (div_nonneg hA0 (sq_nonneg _)) hb
  have hbK : b ≤ K := by dsimp [K]; linarith [div_nonneg hA0 (sq_nonneg epsilon)]
  have hAK : K ≤ A * K := by simpa using mul_le_mul_of_nonneg_right hA hK
  have hGrid : Monotone grid :=
    fun i j hij => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hT.le
  have hGrid0 : grid 0 = 0 := by simp [grid]
  have hStep : ∀ j : ℕ,
      energy (grid (j + 1)) ≤ quarter * energy (grid j) + K * blockEnergy j := by
    intro j
    have htj := hGrid (Nat.le_succ j)
    have hBlock : 0 ≤ blockEnergy j :=
      intervalIntegral.integral_nonneg htj fun s _ => hdensity s
    exact stepFromContraction _ _ _ A b epsilon (henergy _) hBlock hA0 hb heps
      (hRestart j _ htj) (hSmall j)
  let j : ℕ := ⌊t / T⌋₊
  have hdiv : 0 ≤ t / T := div_nonneg ht hT.le
  have hjlo : grid j ≤ t := (le_div_iff₀ hT).1 (Nat.floor_le hdiv)
  have hjhi : t ≤ grid (j + 1) := by
    have h : t / T < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    simpa [grid] using (div_lt_iff₀ hT).1 h |>.le
  have hkernelContinuous : Continuous kernel := by
    dsimp [kernel]
    fun_prop
  have hweighted : ∀ a d,
      IntervalIntegrable (fun s => G * kernel s * density s) volume a d := by
    intro a d
    exact (hint a d).continuousOn_mul (continuous_const.mul hkernelContinuous).continuousOn
  have hInit : A * (quarter ^ j * energy 0) ≤ 4 * A * kernel 0 * energy 0 := by
    have hk : quarter ^ (j + 1) ≤ kernel 0 :=
      kernelLower T (t - 0) hT (j + 1) (by simpa [grid] using hjhi)
    rw [pow_succ] at hk
    have hq : quarter ^ j ≤ 4 * kernel 0 := by dsimp [quarter] at hk; linarith
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq hA0) (henergy 0)
    simpa only [mul_assoc, mul_left_comm A 4] using hmul
  have hFullBlock (i : ℕ) (hi : i < j) :
      A * (quarter ^ (j - 1 - i) * (K * blockEnergy i)) ≤
        ∫ s in (grid i)..(grid (i + 1)), G * kernel s * density s := by
    let c : ℝ := A * K * quarter ^ (j - 1 - i)
    have hcomp : ∀ s ∈ Icc (grid i) (grid (i + 1)),
        c * density s ≤ G * kernel s * density s := by
      intro s hs
      have hnat : (j - 1 - i) + 2 + i = j + 1 := by omega
      have hreal := congrArg (fun n : ℕ => (n : ℝ)) hnat
      push_cast at hreal
      have hslo : (i : ℝ) * T ≤ s := hs.1
      have hUpper : t ≤ ((j : ℝ) + 1) * T := by simpa [grid] using hjhi
      have htime : t - s ≤ (((j - 1 - i) + 2 : ℕ) : ℝ) * T := by
        calc
          _ ≤ ((j : ℝ) + 1) * T - (i : ℝ) * T := sub_le_sub hUpper hslo
          _ = _ := by rw [← hreal]; push_cast; ring
      have hk : quarter ^ ((j - 1 - i) + 2) ≤ kernel s :=
        kernelLower T (t-s) hT ((j - 1 - i) + 2) htime
      rw [pow_add] at hk
      have hq : quarter ^ (j - 1 - i) ≤ 16 * kernel s := by
        dsimp [quarter] at hk
        norm_num at hk
        linarith
      apply mul_le_mul_of_nonneg_right _ (hdensity s)
      calc
        c ≤ A * K * (16 * kernel s) := mul_le_mul_of_nonneg_left hq (mul_nonneg hA0 hK)
        _ = G * kernel s := by dsimp [G]; ring
    have hmono := intervalIntegral.integral_mono_on (hGrid (Nat.le_succ i))
      ((hint (grid i) (grid (i + 1))).const_mul c) (hweighted _ _) hcomp
    rw [intervalIntegral.integral_const_mul] at hmono
    calc
      _ = c * (∫ s in (grid i)..(grid (i + 1)), density s) := by
        dsimp [blockEnergy, c]; ring
      _ ≤ _ := hmono
  have hTail :
      b * (∫ s in (grid j)..t, density s) ≤
        ∫ s in (grid j)..t, G * kernel s * density s := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hjlo ((hint _ _).const_mul b) (hweighted _ _)
    intro s hs
    have htime : t - s ≤ (1 : ℝ) * T := by
      have hleft := hs.1
      simp only [grid, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hjhi hleft
      linarith
    have hk : (1 / 4 : ℝ) ≤ kernel s := by
      simpa [kernel] using kernelLower T (t-s) hT 1 (by simpa using htime)
    apply mul_le_mul_of_nonneg_right _ (hdensity s)
    calc
      b ≤ 4 * (A * K) := by linarith
      _ = G * (1 / 4) := by dsimp [G]; ring
      _ ≤ G * kernel s := mul_le_mul_of_nonneg_left hk (by dsimp [G]; positivity)
  have hIter := geometricEnergyRecurrence (fun i => energy (grid i))
    (fun i => K * blockEnergy i) quarter (by norm_num [quarter]) hStep j
  have hsum : (∑ i ∈ Finset.range j,
      ∫ s in (grid i)..(grid (i + 1)), G * kernel s * density s) =
      ∫ s in 0..(grid j), G * kernel s * density s := by
    rw [← hGrid0]
    exact intervalIntegral.sum_integral_adjacent_intervals (fun _ _ => hweighted _ _)
  have hpartial := hRestart j t hjlo
  have hkernelZero : kernel 0 = Real.exp (-(Real.log 4 / T) * t) := by simp [kernel]
  rw [← hkernelZero]
  change energy t ≤ 4 * A * kernel 0 * energy 0 +
    G * (∫ s in 0..t, kernel s * density s)
  calc
    _ ≤ A * energy (grid j) + b * (∫ s in (grid j)..t, density s) := hpartial
    _ ≤ A * (quarter ^ j * energy 0) +
        (∑ i ∈ Finset.range j, A * (quarter ^ (j - 1 - i) * (K * blockEnergy i))) +
        b * (∫ s in (grid j)..t, density s) := by
      rw [← Finset.mul_sum, ← mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_left (by simpa [hGrid0] using hIter) hA0)
        le_rfl
    _ ≤ 4 * A * kernel 0 * energy 0 +
        (∑ i ∈ Finset.range j, ∫ s in (grid i)..(grid (i + 1)), G * kernel s * density s) +
        (∫ s in (grid j)..t, G * kernel s * density s) :=
      add_le_add (add_le_add hInit (Finset.sum_le_sum fun i hi =>
        hFullBlock i (Finset.mem_range.mp hi))) hTail
    _ = _ := by
      rw [hsum, add_assoc, intervalIntegral.integral_add_adjacent_intervals
        (hweighted 0 (grid j)) (hweighted (grid j) t)]
      simp only [mul_assoc, intervalIntegral.integral_const_mul]

/-- A finite storage bound gives the squared peak bound for any coercive output. -/
theorem peakSquaredFromFiniteStorage (peak storage stateEnergy inputEnergy cH c4 : ℝ)
    (hH : 0 < cH) (hstate : 0 ≤ stateEnergy)
    (hcoercive : cH * peak ^ 2 ≤ storage)
    (hdissip : storage + stateEnergy ≤ c4 * inputEnergy) :
    peak ^ 2 ≤ (c4 / cH) * inputEnergy := by
  have h : peak ^ 2 * cH ≤ c4 * inputEnergy := by linarith [mul_comm cH (peak ^ 2)]
  calc
    peak ^ 2 ≤ (c4 * inputEnergy) / cH := (le_div_iff₀ hH).2 h
    _ = _ := by ring

/-- Pass from uniform finite-window bounds to the integral on the half-line. -/
private theorem halfLineLIntegralLe (density : ℝ → ℝ≥0∞)
    (hDensity : AEMeasurable density volume) (cap : ℝ≥0∞)
    (hWindow : ∀ n : ℕ, (∫⁻ s in Ioc (0 : ℝ) (n : ℝ), density s) ≤ cap) :
    (∫⁻ s in Ioi (0 : ℝ), density s) ≤ cap := by
  let trunc : ℕ → ℝ → ℝ≥0∞ := fun n => (Ioc (0 : ℝ) (n : ℝ)).indicator density
  have htrunc : ∀ n, AEMeasurable (trunc n) volume :=
    fun _ => hDensity.indicator measurableSet_Ioc
  have hmono : ∀ s, Monotone (fun n => trunc n s) := by
    intro s i j hij
    by_cases hs : s ∈ Ioc (0 : ℝ) (i : ℝ)
    · have ht : s ∈ Ioc (0 : ℝ) (j : ℝ) := ⟨hs.1, hs.2.trans (Nat.cast_le.mpr hij)⟩
      simp [trunc, hs, ht]
    · simp [trunc, hs]
  have hlim : (Ioi (0 : ℝ)).indicator density = fun s => ⨆ n, trunc n s := by
    funext s
    by_cases hs : s ∈ Ioi (0 : ℝ)
    · obtain ⟨n, hn⟩ := exists_nat_ge s
      have hh : s ∈ Ioc (0 : ℝ) (n : ℝ) := ⟨hs, hn⟩
      rw [indicator_of_mem hs]
      apply le_antisymm
      · exact le_iSup_of_le n (by simp [trunc, hh])
      · apply iSup_le
        intro k
        by_cases hk : s ∈ Ioc (0 : ℝ) (k : ℝ) <;> simp [trunc, hk]
    · have hnever (n : ℕ) : s ∉ Ioc (0 : ℝ) (n : ℝ) := fun h => hs h.1
      simp [trunc, hs, hnever]
  rw [← lintegral_indicator measurableSet_Ioi, hlim, lintegral_iSup' htrunc (ae_of_all _ hmono)]
  exact iSup_le fun n => by simpa only [trunc, lintegral_indicator measurableSet_Ioc] using hWindow n

/-- A finite-horizon zero-history storage inequality implies the global
half-line L2 gain, with squared-norm densities and the exact gain constant. -/
theorem l2GainFromFiniteDissipation (stateDensity inputDensity : ℝ → ℝ≥0∞)
    (storage : ℕ → ℝ≥0∞) (c3 c4 : ℝ≥0∞)
    (hc3 : c3 ≠ 0) (hc3finite : c3 ≠ ⊤)
    (hStateMeas : AEMeasurable stateDensity volume)
    (hDissip : ∀ n : ℕ,
      storage n + c3 * (∫⁻ s in Ioc (0 : ℝ) (n : ℝ), stateDensity s) ≤
        c4 * (∫⁻ s in Ioc (0 : ℝ) (n : ℝ), inputDensity s)) :
    (∫⁻ s in Ioi (0 : ℝ), stateDensity s) ^ (1/2 : ℝ) ≤
      (c4/c3) ^ (1/2 : ℝ) * (∫⁻ s in Ioi (0 : ℝ), inputDensity s) ^ (1/2 : ℝ) := by
  let total : ℝ≥0∞ := ∫⁻ s in Ioi (0 : ℝ), inputDensity s
  have hWindow (n : ℕ) :
      (∫⁻ s in Ioc (0 : ℝ) (n : ℝ), stateDensity s) ≤ (c4/c3) * total := by
    have hSub : Ioc (0 : ℝ) (n : ℝ) ⊆ Ioi (0 : ℝ) := fun _ h => h.1
    have hInput : (∫⁻ s in Ioc (0 : ℝ) (n : ℝ), inputDensity s) ≤ total :=
      lintegral_mono_set hSub
    have hprod : c3 * (∫⁻ s in Ioc (0 : ℝ) (n : ℝ), stateDensity s) ≤ c4 * total := by
      calc
        _ ≤ storage n + c3 * (∫⁻ s in Ioc (0 : ℝ) (n : ℝ), stateDensity s) :=
          le_add_of_nonneg_left (show 0 ≤ storage n from zero_le)
        _ ≤ c4 * (∫⁻ s in Ioc (0 : ℝ) (n : ℝ), inputDensity s) := hDissip n
        _ ≤ _ := by gcongr
    calc
      _ ≤ (c4 * total) / c3 :=
        (ENNReal.le_div_iff_mul_le (Or.inl hc3) (Or.inl hc3finite)).2
          (by simpa only [mul_comm] using hprod)
      _ = (c4/c3) * total := by simp only [div_eq_mul_inv]; ac_rfl
  have hhalf : 0 ≤ (1/2 : ℝ) := by norm_num
  have hp := ENNReal.rpow_le_rpow (halfLineLIntegralLe stateDensity hStateMeas
    ((c4/c3) * total) hWindow) hhalf
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ hhalf, total] using hp

#print axioms stepFromContraction
#print axioms exponentialMemoryFromContraction
#print axioms peakSquaredFromFiniteStorage
#print axioms l2GainFromFiniteDissipation

end TameDelay
