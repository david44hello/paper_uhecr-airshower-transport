-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Detector-folded histogram cone (definitions for Theorem 2.5)

One energy bin and one fixed shift. Species are a finite type `S`, histogram bins a finite type `K`.
`P : Matrix K S ℝ` has column `P · A` = the normalized bin-probability column of species `A`;
`Z A` is its accepted efficiency.
-/

@[expose] public section
noncomputable section

namespace AirShower

open Matrix

variable {S K : Type*} [Fintype S] [Fintype K]

/-- Observed normalized histogram weights `w̃_A = w_A Z_A / Σ_{A'} w_{A'} Z_{A'}`. -/
def obsWeights (Z w : S → ℝ) : S → ℝ :=
  fun A => w A * Z A / ∑ A', w A' * Z A'

/-- The inverse map `w_A = (w̃_A / Z_A) / Σ_{A'} (w̃_{A'} / Z_{A'})`. -/
def astroWeights (Z wt : S → ℝ) : S → ℝ :=
  fun A => (wt A / Z A) / ∑ A', wt A' / Z A'

/-- Observed normalized bin probabilities of the mixture `w`:
`Σ_A w_A Z_A p_A / Σ_{A'} w_{A'} Z_{A'}`. -/
def obsHist (P : Matrix K S ℝ) (Z w : S → ℝ) : K → ℝ :=
  fun k => (∑ A, w A * Z A * P k A) / ∑ A', w A' * Z A'

/-- Baker–Cousins Poisson deviance (eq. 2.10) of observed counts `n` with total `N` at histogram
weights `wt`. Mathlib's `Real.log 0 = 0` gives the usual `0 · ln 0 = 0` for empty bins. -/
def deviance (P : Matrix K S ℝ) (n : K → ℝ) (N : ℝ) (wt : S → ℝ) : ℝ :=
  2 * ∑ k, (n k * Real.log (n k / (N * (P *ᵥ wt) k)) - (n k - N * (P *ᵥ wt) k))

/-- Where the deviance is finite: simplex points giving every occupied bin positive probability.
Off this set the deviance is `+∞`; the real expression `deviance` is only used on this set. -/
def devDomain (P : Matrix K S ℝ) (n : K → ℝ) : Set (S → ℝ) :=
  {wt | wt ∈ stdSimplex ℝ S ∧ ∀ k, 0 < n k → 0 < (P *ᵥ wt) k}

/-- The occupied-bin rows of `P` have full column rank. -/
def OccupiedFullRank (P : Matrix K S ℝ) (n : K → ℝ) : Prop :=
  ∀ d : S → ℝ, (∀ k, 0 < n k → (P *ᵥ d) k = 0) → d = 0

end AirShower
