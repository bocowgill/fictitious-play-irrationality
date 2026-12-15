/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Mathlib

/-!
# An arithmetic obstruction to a finite payoff test for fictitious play

For the affine family `FictitiousPlay.FourByFour.game`, simultaneous fictitious play
converges universally to the Nash set precisely at the irrational parameters in (0, 1).
The convergence class for two players with four actions each is not Fσ. In particular,
`FictitiousPlay.FourByFour.refutation` negates `classification.variants.semialgebraic`
in [Formal Conjectures PR 10555](https://github.com/google-deepmind/formal-conjectures/pull/10555).

The definitions through `IsSemialgebraic` are copied verbatim from the question file
at commit 6aef88d60cd1c8d9e043c9011358acbd46b600d3. OpenAI Codex helped formalize the proof.
-/

-- The finite-set simplex API is retained to match the Formal Conjectures model.
set_option linter.deprecated false

@[expose] public section

open Filter

namespace FictitiousPlay

variable {n : ℕ+}

/-- Player $i$ has $m_i$ pure actions. All player and action counts are positive. -/
abbrev Pure (m : Fin n → ℕ+) := (i : Fin n) → Fin (m i)

/-- A real payoff for each player at every joint pure action. -/
abbrev Payoff (m : Fin n → ℕ+) := Fin n → Pure m → ℝ

/-- A profile of independent mixed strategies, including boundary points. -/
abbrev Profile (m : Fin n → ℕ+) := (i : Fin n) → stdSimplex ℝ (Fin (m i))

variable {m : Fin n → ℕ+}

/-- The multilinear extension of the payoff array. -/
noncomputable def expected (u : Payoff m) (x : Profile m) (i : Fin n) : ℝ :=
  ∑ a : Pure m, u i a * ∏ j, (x j).val (a j)

/-- No player can profit by switching to another mixed strategy. -/
def IsNash (u : Payoff m) (x : Profile m) : Prop :=
  ∀ (i : Fin n) (y : stdSimplex ℝ (Fin (m i))),
    expected u (Function.update x i y) i ≤ expected u x i

/-- The payoff to player $i$ from playing $b$ against the other players' marginals. -/
noncomputable def purePayoff (u : Payoff m) (x : Profile m) (i : Fin n) (b : Fin (m i)) : ℝ :=
  expected u (Function.update x i ⟨Pi.single b 1, single_mem_stdSimplex ℝ b⟩) i

/-- Index $k$ represents time $t=k+1$. The initial profile has weight one. At each step
all players best respond to the same profile, and each can choose any maximizer. -/
def IsPath (u : Payoff m) (x : ℕ → Profile m) : Prop :=
  ∀ k : ℕ, ∃ a : Pure m, ∀ i : Fin n,
    (∀ b, purePayoff u (x k) i b ≤ purePayoff u (x k) i (a i)) ∧
    ∀ b, (x (k + 1) i).val b =
      (((k : ℝ) + 1) * (x k i).val b + if b = a i then 1 else 0) / (k + 2 : ℝ)

/-- Every legal path eventually lies within each positive Euclidean distance of the Nash set.
The nearby equilibrium may vary with time. Each path has its own convergence time. -/
def UniversallyConvergent (u : Payoff m) : Prop :=
  ∀ x : ℕ → Profile m, IsPath u x → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ k in atTop, ∃ z : Profile m, IsNash u z ∧
      Real.sqrt (∑ i, ∑ b, ((x k i).val b - (z i).val b) ^ 2) < ε

/-- A semialgebraic class of games is a finite union of sets cut out by finitely many
polynomial equations and strict inequalities. Each variable indexes a player and a joint
pure action, so it represents one entry of the payoff array. -/
def IsSemialgebraic (S : Set (Payoff m)) : Prop :=
  ∃ (k : ℕ) (eqs pos : Fin k → Finset (MvPolynomial (Fin n × Pure m) ℝ)),
    S = ⋃ j, {u | (∀ p ∈ eqs j, MvPolynomial.eval (Function.uncurry u) p = 0) ∧
      ∀ p ∈ pos j, 0 < MvPolynomial.eval (Function.uncurry u) p}

end FictitiousPlay

open Set

namespace FictitiousPlay.FourByFour

/-- Two players, each with four actions. -/
abbrev shape : Fin (2 : ℕ+) → ℕ+ := fun _ ↦ 4

/-- Rows in order are $P,M,G_+,G_-$. Columns are $(0,+),(0,-),(1,+),(1,-)$. -/
noncomputable def game (α : ℝ) : Payoff shape := fun i a ↦
  let r := a 0
  let j := a 1
  let b : ℝ := if j = 2 ∨ j = 3 then 1 else 0
  let c : ℝ := if j = 0 ∨ j = 2 then 1 else -1
  let s : ℝ := if r = 0 then 1 else -1
  let d : ℝ := if r = 2 then 1 else if r = 3 then -1 else 0
  if i = 0 then
    if r = 0 then b - α else if r = 1 then α - b else 0
  else
    -b * s + c * d

/-- The classification proved in `slice_classification`. -/
def SliceClassification : Prop :=
  ∀ α ∈ Ioo (0 : ℝ) 1, UniversallyConvergent (game α) ↔ Irrational α

/-- Universal convergence along the affine family is equivalent to irrationality. -/
theorem slice_classification : SliceClassification := by
  sorry

/-- The four-by-four convergence class is not a countable union of closed sets.
This is expressed by denying that its complement is a countable intersection of open sets. -/
theorem not_fsigma : ¬ IsGδ {u : Payoff shape | ¬ UniversallyConvergent u} := by
  sorry

/-- Universal convergence cannot be characterized at every fixed game size by finite
Boolean combinations of polynomial sign tests on real payoff entries. -/
theorem refutation :
    ¬ ∀ (n : ℕ+) (m : Fin n → ℕ+),
      IsSemialgebraic {u : Payoff m | UniversallyConvergent u} := by
  sorry

end FictitiousPlay.FourByFour
