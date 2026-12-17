-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance

/-!
# Hybrid fluorescence–surface statistics (definitions for Theorem 2.7)

Events are indexed by `Fin n`. For event `i`: fluorescence energy `E i`, shower maximum `X i`,
surface signal `S i`. Sample moments use the normalization `1/n`; every invariance below holds for
any normalization.
-/

@[expose] public section
noncomputable section

namespace AirShower

open MeasureTheory ProbabilityTheory

variable {n : ℕ}

/-- Sample mean. -/
def sMean (x : Fin n → ℝ) : ℝ := (∑ i, x i) / n

/-- Sample covariance. -/
def sCov (x y : Fin n → ℝ) : ℝ := (∑ i, (x i - sMean x) * (y i - sMean y)) / n

/-- Pearson correlation `r_P`. -/
def pearson (x y : Fin n → ℝ) : ℝ := sCov x y / Real.sqrt (sCov x x * sCov y y)

open Classical in
/-- Average (mid) rank of `x i` among `x`: ranks `1, …, n`, ties get their average rank. -/
def avgRank (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ((Finset.univ.filter fun j => x j < x i).card : ℝ) +
    (((Finset.univ.filter fun j => x j = x i).card : ℝ) + 1) / 2

/-- Spearman rank correlation `r_S`: Pearson correlation of the rank vectors. -/
def spearman (x y : Fin n → ℝ) : ℝ := pearson (avgRank x) (avgRank y)

open Classical in
/-- Count used by the Gideon–Hollister coefficient: among events of `x`-rank `≤ i`, those whose
(possibly reversed) `y`-rank exceeds `i`. -/
def ghCount (rx ry : Fin n → ℝ) (rev : Bool) (i : ℕ) : ℕ :=
  (Finset.univ.filter fun k =>
    rx k ≤ i ∧ (i : ℝ) < (if rev then (n : ℝ) + 1 - ry k else ry k)).card

/-- Gideon–Hollister rank correlation `r_G`
`(max_i #{k : rx_k ≤ i, n+1-ry_k > i} - max_i #{k : rx_k ≤ i, ry_k > i}) / ⌊n/2⌋`, written on the
rank vectors; for untied data it is the 1987 coefficient; with ties it is only a mid-rank extension
(it can leave `[-1, 1]`, e.g. `x = y = (1, 1, 2)` gives `2`). -/
def gideonHollister (x y : Fin n → ℝ) : ℝ :=
  ((((Finset.range n).sup (fun i => ghCount (avgRank x) (avgRank y) true (i + 1)) : ℕ) : ℝ) -
      (((Finset.range n).sup (fun i => ghCount (avgRank x) (avgRank y) false (i + 1)) : ℕ) : ℝ)) /
    ((n / 2 : ℕ) : ℝ)

/-- Fixed-slope detrended depth of one event, `X* = X - D_E log₁₀(E/E₀)`. -/
def detX (DE E0 E X : ℝ) : ℝ := X - DE * Real.logb 10 (E / E0)

/-- Fixed-slope detrended log surface signal of one event, `ln S* = ln S - B⁻¹ ln(E/E₀)`. -/
def detLnS (B E0 E S : ℝ) : ℝ := Real.log S - B⁻¹ * Real.log (E / E0)

/-- Residuals of the sample ordinary-least-squares fit of `y` on `(1, t)`. -/
def olsResid (t y : Fin n → ℝ) : Fin n → ℝ :=
  fun i => y i - ((sMean y - sCov t y / sCov t t * sMean t) + sCov t y / sCov t t * t i)

/-- Weighted (between-species) covariance `Cov_w(f, g)` over a finite species set. -/
def wCov {ι : Type*} [Fintype ι] (w f g : ι → ℝ) : ℝ :=
  ∑ A, w A * f A * g A - (∑ A, w A * f A) * (∑ A, w A * g A)

/-- Mixture law `Σ_A w_A ν_A` of species-conditional joint laws of `(X*, ln S*)`. -/
def mixLaw {ι : Type*} [Fintype ι] (w : ι → ℝ) (ν : ι → Measure (ℝ × ℝ)) : Measure (ℝ × ℝ) :=
  ∑ A, ENNReal.ofReal (w A) • ν A

/-- Pearson correlation of the two coordinates under a joint law. -/
def lawPearson (ν : Measure (ℝ × ℝ)) : ℝ :=
  cov[Prod.fst, Prod.snd; ν] / Real.sqrt (Var[Prod.fst; ν] * Var[Prod.snd; ν])

end AirShower
