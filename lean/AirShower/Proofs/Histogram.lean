-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AirShower.Defs.Histogram
public import Mathlib.Analysis.Convex.Extrema
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Proofs for Theorem 2.5 (detector-folded histogram cone)

(1) `w ↦ w̃` is a bijection of the simplex with inverse `astroWeights`, the observed histogram is
`P w̃`, and pure-species vertices are fixed.
(2) The Baker–Cousins deviance is convex on its finite domain (strictly convex under occupied-bin
full rank), so local minima are global and the minimizer is unique under full rank.
-/

public section
noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace AirShower

open Matrix

section Histogram

variable {S K : Type*} [Fintype S] [DecidableEq S] [Fintype K]

/-! ## Part (1): the simplex bijection -/

/-- A simplex point has positive pairing with a positive vector. -/
theorem hist_simplex_pairing_pos {w g : S → ℝ} (hw : w ∈ stdSimplex ℝ S)
    (hg : ∀ A, 0 < g A) : 0 < ∑ A, w A * g A := by
  obtain ⟨hw0, hw1⟩ := hw
  have hex : ∃ A, 0 < w A := by
    by_contra h
    push Not at h
    have h0 : ∑ A, w A = 0 := Finset.sum_eq_zero (fun A _ => le_antisymm (h A) (hw0 A))
    linarith
  obtain ⟨A, hA⟩ := hex
  exact Finset.sum_pos' (fun B _ => mul_nonneg (hw0 B) (hg B).le)
    ⟨A, Finset.mem_univ _, mul_pos hA (hg A)⟩

theorem hist_obs_denom_pos {Z w : S → ℝ} (hZ : ∀ A, 0 < Z A) (hw : w ∈ stdSimplex ℝ S) :
    0 < ∑ A, w A * Z A :=
  hist_simplex_pairing_pos hw hZ

theorem hist_astro_denom_pos {Z wt : S → ℝ} (hZ : ∀ A, 0 < Z A) (hw : wt ∈ stdSimplex ℝ S) :
    0 < ∑ A, wt A / Z A := by
  simp only [div_eq_mul_inv]
  exact hist_simplex_pairing_pos hw (fun A => inv_pos.2 (hZ A))

theorem hist_obsWeights_mem {Z w : S → ℝ} (hZ : ∀ A, 0 < Z A) (hw : w ∈ stdSimplex ℝ S) :
    obsWeights Z w ∈ stdSimplex ℝ S := by
  have hD := hist_obs_denom_pos hZ hw
  refine ⟨fun A => div_nonneg (mul_nonneg (hw.1 A) (hZ A).le) hD.le, ?_⟩
  simp only [obsWeights]
  rw [← Finset.sum_div, div_self hD.ne']

theorem hist_astroWeights_mem {Z wt : S → ℝ} (hZ : ∀ A, 0 < Z A) (hw : wt ∈ stdSimplex ℝ S) :
    astroWeights Z wt ∈ stdSimplex ℝ S := by
  have hE := hist_astro_denom_pos hZ hw
  refine ⟨fun A => div_nonneg (div_nonneg (hw.1 A) (hZ A).le) hE.le, ?_⟩
  simp only [astroWeights]
  rw [← Finset.sum_div, div_self hE.ne']

theorem hist_astro_obs {Z w : S → ℝ} (hZ : ∀ A, 0 < Z A) (hw : w ∈ stdSimplex ℝ S) :
    astroWeights Z (obsWeights Z w) = w := by
  have hD := hist_obs_denom_pos hZ hw
  have h1 : ∀ B, obsWeights Z w B / Z B = w B / ∑ A, w A * Z A := fun B => by
    have hZB := (hZ B).ne'
    simp only [obsWeights]
    field_simp
  funext A
  simp only [astroWeights, h1]
  rw [← Finset.sum_div, hw.2]
  field_simp

theorem hist_obs_astro {Z wt : S → ℝ} (hZ : ∀ A, 0 < Z A) (hw : wt ∈ stdSimplex ℝ S) :
    obsWeights Z (astroWeights Z wt) = wt := by
  have hE := hist_astro_denom_pos hZ hw
  have h1 : ∀ B, astroWeights Z wt B * Z B = wt B / ∑ A, wt A / Z A := fun B => by
    have hZB := (hZ B).ne'
    simp only [astroWeights]
    field_simp
  funext A
  simp only [obsWeights, h1]
  rw [← Finset.sum_div, hw.2]
  field_simp

theorem hist_obs_single {Z : S → ℝ} (hZ : ∀ A, 0 < Z A) (A : S) :
    obsWeights Z (Pi.single A 1) = Pi.single A 1 := by
  have hsum : ∑ B, (Pi.single A (1 : ℝ) : S → ℝ) B * Z B = Z A := by
    simp [Pi.single_apply]
  funext B
  simp only [obsWeights, hsum]
  by_cases hB : B = A
  · subst hB
    simp [(hZ B).ne']
  · simp [hB]

theorem hist_obsHist {P : Matrix K S ℝ} {Z w : S → ℝ} :
    obsHist P Z w = P *ᵥ obsWeights Z w := by
  funext k
  simp only [obsHist, Matrix.mulVec, dotProduct, obsWeights]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun A _ => ?_
  ring

/-- **Theorem 2.5(1)**. -/
theorem thm_2_5_1_proved (P : Matrix K S ℝ) (Z : S → ℝ) (hZ : ∀ A, 0 < Z A) :
    Set.BijOn (obsWeights Z) (stdSimplex ℝ S) (stdSimplex ℝ S) ∧
      Set.InvOn (astroWeights Z) (obsWeights Z) (stdSimplex ℝ S) (stdSimplex ℝ S) ∧
      (∀ w ∈ stdSimplex ℝ S, obsHist P Z w = P *ᵥ obsWeights Z w) ∧
      ∀ w ∈ stdSimplex ℝ S, ∀ A, obsWeights Z w = Pi.single A 1 ↔ w = Pi.single A 1 := by
  have hinv : Set.InvOn (astroWeights Z) (obsWeights Z) (stdSimplex ℝ S) (stdSimplex ℝ S) :=
    ⟨fun w hw => hist_astro_obs hZ hw, fun wt hwt => hist_obs_astro hZ hwt⟩
  refine ⟨hinv.bijOn (fun w hw => hist_obsWeights_mem hZ hw)
    (fun wt hwt => hist_astroWeights_mem hZ hwt), hinv, fun w _ => hist_obsHist, ?_⟩
  intro w hw A
  constructor
  · intro h
    have hs : Pi.single A (1 : ℝ) ∈ stdSimplex ℝ S := single_mem_stdSimplex ℝ A
    calc w = astroWeights Z (obsWeights Z w) := (hist_astro_obs hZ hw).symm
      _ = astroWeights Z (obsWeights Z (Pi.single A 1)) := by rw [h, hist_obs_single hZ]
      _ = Pi.single A 1 := hist_astro_obs hZ hs
  · rintro rfl
    exact hist_obs_single hZ A

/-! ## Part (2): convexity of the deviance -/

/-- One bin's contribution to the deviance (without the overall factor 2). -/
def histDevTerm (m N t : ℝ) : ℝ := m * Real.log (m / (N * t)) - (m - N * t)

theorem hist_deviance_eq (P : Matrix K S ℝ) (n : K → ℝ) (N : ℝ) (wt : S → ℝ) :
    deviance P n N wt = 2 * ∑ k, histDevTerm (n k) N ((P *ᵥ wt) k) := by
  simp only [deviance, histDevTerm]

theorem hist_devTerm_zero (N t : ℝ) : histDevTerm 0 N t = N * t := by
  simp [histDevTerm]

theorem hist_devTerm_pos {m N t : ℝ} (hm : 0 < m) (hN : 0 < N) (ht : 0 < t) :
    histDevTerm m N t = m * (Real.log m - Real.log N - Real.log t) - (m - N * t) := by
  simp only [histDevTerm]
  rw [Real.log_div hm.ne' (mul_pos hN ht).ne', Real.log_mul hN.ne' ht.ne']
  ring

theorem hist_mulVec_comb (P : Matrix K S ℝ) (x y : S → ℝ) (a b : ℝ) (k : K) :
    (P *ᵥ (a • x + b • y)) k = a * (P *ᵥ x) k + b * (P *ᵥ y) k := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  rfl

theorem hist_comb_pos {u v a b : ℝ} (hu : 0 < u) (hv : 0 < v) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : 0 < a * u + b * v := by
  have h := (convex_Ioi (0 : ℝ)) (Set.mem_Ioi.2 hu) (Set.mem_Ioi.2 hv) ha hb hab
  simpa only [smul_eq_mul, Set.mem_Ioi] using h

/-- The algebraic identity behind both convexity statements for an occupied bin. -/
theorem hist_devTerm_gap {m N u v a b : ℝ} (hm : 0 < m) (hN : 0 < N) (hu : 0 < u) (hv : 0 < v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * histDevTerm m N u + b * histDevTerm m N v - histDevTerm m N (a * u + b * v) =
      m * (Real.log (a * u + b * v) - (a * Real.log u + b * Real.log v)) := by
  rw [hist_devTerm_pos hm hN hu, hist_devTerm_pos hm hN hv,
    hist_devTerm_pos hm hN (hist_comb_pos hu hv ha hb hab)]
  linear_combination (m * Real.log m - m * Real.log N - m) * hab

theorem hist_devTerm_convex {m N u v a b : ℝ} (hN : 0 < N) (hm : 0 ≤ m)
    (huv : 0 < m → 0 < u ∧ 0 < v) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    histDevTerm m N (a * u + b * v) ≤ a * histDevTerm m N u + b * histDevTerm m N v := by
  rcases hm.eq_or_lt with h0 | hpos
  · rw [← h0, hist_devTerm_zero, hist_devTerm_zero, hist_devTerm_zero]
    exact le_of_eq (by ring)
  · obtain ⟨hu, hv⟩ := huv hpos
    have hconc := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 hu) (Set.mem_Ioi.2 hv) ha hb hab
    simp only [smul_eq_mul] at hconc
    have hgap := hist_devTerm_gap hpos hN hu hv ha hb hab
    have hnn : 0 ≤ m * (Real.log (a * u + b * v) - (a * Real.log u + b * Real.log v)) :=
      mul_nonneg hpos.le (sub_nonneg.2 hconc)
    linarith

theorem hist_devTerm_strict {m N u v a b : ℝ} (hN : 0 < N) (hm : 0 < m) (hu : 0 < u) (hv : 0 < v)
    (huv : u ≠ v) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    histDevTerm m N (a * u + b * v) < a * histDevTerm m N u + b * histDevTerm m N v := by
  have hconc := strictConcaveOn_log_Ioi.2 (Set.mem_Ioi.2 hu) (Set.mem_Ioi.2 hv) huv ha hb hab
  simp only [smul_eq_mul] at hconc
  have hgap := hist_devTerm_gap hm hN hu hv ha.le hb.le hab
  have hpos : 0 < m * (Real.log (a * u + b * v) - (a * Real.log u + b * Real.log v)) :=
    mul_pos hm (sub_pos.2 hconc)
  linarith

theorem hist_devDomain_convex (P : Matrix K S ℝ) (n : K → ℝ) : Convex ℝ (devDomain P n) := by
  intro x hx y hy a b ha hb hab
  simp only [devDomain, Set.mem_setOf_eq] at hx hy ⊢
  refine ⟨convex_stdSimplex ℝ S hx.1 hy.1 ha hb hab, fun k hk => ?_⟩
  rw [hist_mulVec_comb]
  exact hist_comb_pos (hx.2 k hk) (hy.2 k hk) ha hb hab

theorem hist_deviance_comb (P : Matrix K S ℝ) (n : K → ℝ) (N : ℝ) (x y : S → ℝ) (a b : ℝ) :
    a • deviance P n N x + b • deviance P n N y =
      2 * ∑ k, (a * histDevTerm (n k) N ((P *ᵥ x) k) + b * histDevTerm (n k) N ((P *ᵥ y) k)) := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hist_deviance_eq,
    hist_deviance_eq, smul_eq_mul, smul_eq_mul]
  ring

theorem hist_deviance_convexOn {P : Matrix K S ℝ} {n : K → ℝ} {N : ℝ} (hN : 0 < N)
    (hn : ∀ k, 0 ≤ n k) : ConvexOn ℝ (devDomain P n) (deviance P n N) := by
  refine ⟨hist_devDomain_convex P n, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [devDomain, Set.mem_setOf_eq] at hx hy
  rw [hist_deviance_comb, hist_deviance_eq]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by norm_num)
  rw [hist_mulVec_comb]
  exact hist_devTerm_convex hN (hn k) (fun hk => ⟨hx.2 k hk, hy.2 k hk⟩) ha hb hab

theorem hist_exists_separating_bin {P : Matrix K S ℝ} {n : K → ℝ} (hfr : OccupiedFullRank P n)
    {x y : S → ℝ} (hxy : x ≠ y) : ∃ k, 0 < n k ∧ (P *ᵥ x) k ≠ (P *ᵥ y) k := by
  by_contra hcon
  push Not at hcon
  apply hxy
  have hd := hfr (x - y) (fun k hk => by rw [Matrix.mulVec_sub, Pi.sub_apply, hcon k hk, sub_self])
  exact sub_eq_zero.1 hd

theorem hist_deviance_strictConvexOn {P : Matrix K S ℝ} {n : K → ℝ} {N : ℝ} (hN : 0 < N)
    (hn : ∀ k, 0 ≤ n k) (hfr : OccupiedFullRank P n) :
    StrictConvexOn ℝ (devDomain P n) (deviance P n N) := by
  refine ⟨hist_devDomain_convex P n, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  simp only [devDomain, Set.mem_setOf_eq] at hx hy
  rw [hist_deviance_comb, hist_deviance_eq]
  refine mul_lt_mul_of_pos_left ?_ (by norm_num)
  obtain ⟨k₀, hk₀, hne⟩ := hist_exists_separating_bin hfr hxy
  refine Finset.sum_lt_sum (fun k _ => ?_) ⟨k₀, Finset.mem_univ _, ?_⟩
  · rw [hist_mulVec_comb]
    exact hist_devTerm_convex hN (hn k) (fun hk => ⟨hx.2 k hk, hy.2 k hk⟩) ha.le hb.le hab
  · rw [hist_mulVec_comb]
    exact hist_devTerm_strict hN hk₀ (hx.2 k₀ hk₀) (hy.2 k₀ hk₀) hne ha hb hab

/-- **Theorem 2.5(2)**. -/
theorem thm_2_5_2_proved (P : Matrix K S ℝ) (n : K → ℝ) (N : ℝ) (hN : 0 < N) (hn : ∀ k, 0 ≤ n k) :
    Convex ℝ (devDomain P n) ∧ ConvexOn ℝ (devDomain P n) (deviance P n N) ∧
      (∀ w ∈ devDomain P n, IsLocalMinOn (deviance P n N) (devDomain P n) w →
        IsMinOn (deviance P n N) (devDomain P n) w) ∧
      (OccupiedFullRank P n →
        StrictConvexOn ℝ (devDomain P n) (deviance P n N) ∧
          ∀ w₁ ∈ devDomain P n, ∀ w₂ ∈ devDomain P n,
            IsMinOn (deviance P n N) (devDomain P n) w₁ →
              IsMinOn (deviance P n N) (devDomain P n) w₂ → w₁ = w₂) := by
  have hconv := hist_deviance_convexOn (P := P) hN hn
  refine ⟨hist_devDomain_convex P n, hconv,
    fun w hw hloc => IsMinOn.of_isLocalMinOn_of_convexOn hw hloc hconv, fun hfr => ?_⟩
  have hstrict := hist_deviance_strictConvexOn (P := P) hN hn hfr
  exact ⟨hstrict, fun w₁ h₁ w₂ h₂ hm₁ hm₂ => hstrict.eq_of_isMinOn hm₁ hm₂ h₁ h₂⟩

end Histogram

end AirShower
