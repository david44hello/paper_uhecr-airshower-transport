-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Convex.Function

/-!
# Mixture moments at fixed energy

The index type ranges over the species. For 56 masses take `Fin 56`,
with index 0 for the proton. The argument `v` stores variances, i.e. squared widths.
-/

@[expose] public section
noncomputable section
namespace AirShower

variable {ι : Type*} [Fintype ι]

def probability (w : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

def avg (w x : ι → ℝ) : ℝ := ∑ i, w i * x i

def mixVar (w μ v : ι → ℝ) : ℝ :=
  avg w v + avg w (fun i => μ i ^ 2) - avg w μ ^ 2

def pairVar (t a b x y : ℝ) : ℝ :=
  t * a + (1 - t) * b + t * (1 - t) * (x - y)^2

/-- Weights of a proton and a single heavy species. -/
def edge [DecidableEq ι] (p h : ι) (t : ℝ) (i : ι) : ℝ :=
  (if i = p then t else 0) + (if i = h then 1-t else 0)

/-- Proton fractions attained by mixtures meeting the observed variance ceiling. -/
def fractions (p : ι) (μ v : ι → ℝ) (cap : ℝ) : Set ℝ :=
  {t | ∃ w, probability w ∧ w p = t ∧ mixVar w μ v ≤ cap}

/-- Rationalized endpoint for species variances `a,b` and means `x,y`. -/
def endpoint (a b x y cap : ℝ) : ℝ :=
  let q := (x - y)^2
  let d := a - b + q
  2 * (cap - b) / (d + Real.sqrt (d^2 - 4 * q * (cap - b)))

/-- Squared width at mass `A`, interpolating proton and iron variances. -/
def massVar (vp vf β A : ℝ) : ℝ :=
  vf + (vp - vf) * (1 - Real.log A / Real.log 56) ^ β

/-- Lower variance bound for a first-interaction length, cascade width floor and correlation cap. -/
def varianceFloor (l s₀ ρ : ℝ) : ℝ :=
  (1 - ρ^2) * l^2 + max 0 (s₀ - ρ * l) ^ 2

/-- Squared orthant distance with a positive semidefinite weight matrix. -/
def orthantDistSq (Q : Matrix ι ι ℝ) (s obs : ι → ℝ) (ε : ℝ) : ℝ :=
  sInf {r | ∃ d : ι → ℝ, (∀ i, 0 ≤ d i) ∧
    (fun x => dotProduct x (Q.mulVec x)) (fun i => (1+ε) * s i + d i - obs i) = r}

/-- `σ_min := min_{h ≠ p} σ_h`, the smallest heavy-species width (Theorem 2.4). -/
def sigmaMin [DecidableEq ι] [Nontrivial ι] (p : ι) (σ : ι → ℝ) : ℝ :=
  (Finset.univ.erase p).inf' (by obtain ⟨h, hh⟩ := exists_ne p; exact ⟨h, by simp [hh]⟩) σ

end AirShower
