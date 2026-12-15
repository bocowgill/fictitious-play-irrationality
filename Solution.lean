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

theorem continuous_game : Continuous game := by
  refine continuous_pi fun i ↦ continuous_pi fun a ↦ ?_
  simp only [game]
  split_ifs <;> fun_prop

/-- Weight at time $k+1$ on the two columns with $b=1$. -/
noncomputable def frequency (x : ℕ → Profile shape) (k : ℕ) : ℝ :=
  (x k 1).val 2 + (x k 1).val 3

/-- Removing the initial weight from the cumulative frequency leaves an integer. -/
theorem cumulative {u : Payoff shape} {x : ℕ → Profile shape} (hx : IsPath u x) (k : ℕ) :
    ∃ m : ℤ, (k + 1 : ℝ) * frequency x k = frequency x 0 + m := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨a, ha⟩ := hx k
    refine ⟨m + (if 2 = a 1 then 1 else 0) + (if 3 = a 1 then 1 else 0), ?_⟩
    have h : (k : ℝ) + 2 ≠ 0 := by positivity
    unfold frequency at *
    rw [(ha 1).2 2, (ha 1).2 3, Nat.cast_succ, add_assoc (k : ℝ), one_add_one_eq_two,
      mul_add, mul_div_cancel₀ _ h, mul_div_cancel₀ _ h]
    simp only [Int.cast_add, Int.cast_ite, Int.cast_zero, Int.cast_one]
    linarith

/-- An irrational indifference threshold can be hit at most once along any legal path. -/
theorem unique_hit {u : Payoff shape} {x : ℕ → Profile shape} (hx : IsPath u x)
    {α : ℝ} (hα : Irrational α) {k l : ℕ} (hk : frequency x k = α)
    (hl : frequency x l = α) : k = l := by
  obtain ⟨m, hm⟩ := cumulative hx k
  obtain ⟨n, hn⟩ := cumulative hx l
  rw [hk] at hm
  rw [hl] at hn
  by_contra h
  have hne : (k : ℤ) - l ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  apply (hα.intCast_mul hne).ne_int (m - n)
  push_cast
  linarith

/-- The slice classification implies that the full four-by-four convergence class
cannot be a countable union of closed sets. Equivalently its complement is not $G_δ$. -/
theorem not_fsigma_of_slice (hs : SliceClassification) :
    ¬ IsGδ {u : Payoff shape | ¬ UniversallyConvergent u} := by
  intro h
  let U := Ioo (0 : ℝ) 1
  let T := Uᶜ ∪ game ⁻¹' {u : Payoff shape | ¬ UniversallyConvergent u}
  have hT : IsGδ T := isOpen_Ioo.isClosed_compl.isGδ.union (h.preimage continuous_game)
  have hd : Dense T := by
    refine (Rat.denseRange_cast (𝕜 := ℝ)).mono ?_
    rintro _ ⟨q, rfl⟩
    by_cases hq : (q : ℝ) ∈ U
    · exact Or.inr fun hu ↦ ((hs _ hq).mp hu).ne_rat q rfl
    · exact Or.inl hq
  have hd' := Dense.inter_of_Gδ IsGδ.setOfPred_irrational hT dense_irrational hd
  obtain ⟨α, hα, hirr, hbad⟩ :=
    hd'.inter_open_nonempty U isOpen_Ioo (nonempty_Ioo.mpr zero_lt_one)
  exact hbad.elim (fun h' ↦ h' hα) (fun h' ↦ h' ((hs α hα).mpr hirr))

/-- The complement of a semialgebraic payoff class is a countable intersection of open sets. -/
theorem isGδ_compl_of_semialgebraic {n : ℕ+} {m : Fin n → ℕ+} {S : Set (Payoff m)}
    (h : IsSemialgebraic S) : IsGδ Sᶜ := by
  obtain ⟨k, eqs, pos, rfl⟩ := h
  have hc (p : MvPolynomial (Fin n × Pure m) ℝ) :
      Continuous (fun u : Payoff m ↦ MvPolynomial.eval (Function.uncurry u) p) :=
    (MvPolynomial.continuous_eval p).comp
      (continuous_pi fun ia ↦ (continuous_apply ia.2).comp (continuous_apply ia.1))
  rw [compl_iUnion]
  refine IsGδ.iInter fun j ↦ ?_
  rw [ofPred_and, compl_inter]
  refine IsGδ.union (IsOpen.isGδ (isOpen_compl_iff.mpr ?_))
    (IsClosed.isGδ (isClosed_compl_iff.mpr ?_))
  · simp only [ofPred_forall]
    exact isClosed_iInter fun p ↦ isClosed_iInter fun _ ↦ isClosed_eq (hc p) continuous_const
  · simp only [ofPred_forall]
    exact isOpen_biInter_finset fun p _ ↦ isOpen_lt continuous_const (hc p)

/-- Reduce the negation of the third statement to the classification on this line. -/
theorem not_semialgebraic_of_slice (hs : SliceClassification) :
    ¬ ∀ (n : ℕ+) (m : Fin n → ℕ+),
      IsSemialgebraic {u : Payoff m | UniversallyConvergent u} := by
  intro h
  exact not_fsigma_of_slice hs (isGδ_compl_of_semialgebraic (h 2 shape))

end FictitiousPlay.FourByFour

/- ## Payoffs and best responses in the four-action family -/

open Filter Set Topology
noncomputable section
namespace FictitiousPlay.FourByFour
set_option maxHeartbeats 1200000

abbrev Mix := ↥(stdSimplex ℝ (Fin 4))
abbrev X := Fin 2 → Mix
abbrev Act := Fin 2 → Fin 4
abbrev St := ℕ × X

def B (y : Mix) : ℝ := y.val 2 + y.val 3
def S (x : Mix) : ℝ := x.val 0 - x.val 1 - x.val 2 - x.val 3
def D (x : Mix) : ℝ := x.val 2 - x.val 3
def A (y : Mix) : ℝ := y.val 0 + y.val 2
def C (y : Mix) : ℝ := 2 * A y - 1
def R (x : Mix) : ℝ := x.val 0 - x.val 1

lemma total (x : Mix) : x.val 0 + x.val 1 + x.val 2 + x.val 3 = 1 := by
  have h := x.property.2
  rw [Fin.sum_univ_four] at h
  linarith

def raw (α : ℝ) : Fin 2 → Act → ℝ := fun i a ↦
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

def ev (α : ℝ) (x : X) (i : Fin 2) := ∑ a : Act, raw α i a * ∏ j, (x j).val (a j)

/-- The fixed-size notation is definitionally the same payoff array as the game above. -/
lemma raw_eq_game (α : ℝ) (i : Fin 2) (a : Act) : raw α i a = game α i a := rfl

lemma ev_eq_expected (α : ℝ) (x : X) (i : Fin 2) :
    ev α x i = expected (game α) x i := rfl

lemma expand (α : ℝ) (x : X) (i : Fin 2) :
    ev α x i =
      ∑ r : Fin 4, ∑ j : Fin 4, raw α i ![r,j] * ((x 0).val r * (x 1).val j) := by
  refine ((finTwoArrowEquiv (Fin 4)).symm.sum_comp
    (fun a : Act ↦ raw α i a * ∏ j : Fin 2, (x j).val (a j))).symm.trans ?_
  rw [Fintype.sum_prod_type]
  simp only [Fin.prod_univ_two]
  rfl

lemma row (α : ℝ) (x : X) :
    ev α x 0 = R (x 0) * (B (x 1) - α) := by
  rw [expand]
  simp (config := { decide := true }) [Fin.sum_univ_four, raw, R, B]
  linear_combination -α * ((x 0).val 0 - (x 0).val 1) * total (x 1)

lemma col (α : ℝ) (x : X) :
    ev α x 1 = -B (x 1) * S (x 0) + C (x 1) * D (x 0) := by
  rw [expand]
  simp (config := { decide := true }) [Fin.sum_univ_four, raw, S, D, C, A, B]
  linear_combination -((x 0).val 2 - (x 0).val 3) * total (x 1)

def mass (r : Fin 4) : Mix := ⟨Pi.single r 1, single_mem_stdSimplex ℝ r⟩
def b (j : Fin 4) := B (mass j)
def c (j : Fin 4) := C (mass j)
def s (r : Fin 4) := S (mass r)
def d (r : Fin 4) := D (mass r)
def f (r : Fin 4) := R (mass r)
def plus (j : Fin 4) := A (mass j)

def resp (α : ℝ) (x : X) (i : Fin 2) (r : Fin 4) := ev α (Function.update x i (mass r)) i

lemma pr (α : ℝ) (x : X) (r : Fin 4) :
    resp α x 0 r = f r * (B (x 1) - α) := by
  unfold resp
  rw [row]
  simp [Function.update, f, mass]

lemma pc (α : ℝ) (x : X) (j : Fin 4) :
    resp α x 1 j = -b j * S (x 0) + c j * D (x 0) := by
  unfold resp
  rw [col]
  simp [Function.update, b, c, mass]

def T (z : St) : ℝ := z.1 + 1
def V (α : ℝ) (z : St) := T z * (B (z.2 1) - α)
def W (z : St) := T z * S (z.2 0)
def H (z : St) := T z * D (z.2 0)
def Y (z : St) := T z * A (z.2 1)
lemma tp (z : St) : 0 < T z := by unfold T; positivity

def ORow (v : ℝ) (r : Fin 4) : Prop :=
  (v ≤ 0 ∨ r = 0) ∧ (0 ≤ v ∨ r = 1)
def OCol (w h : ℝ) (j : Fin 4) : Prop :=
  ((b j = 0 ∧ 0 ≤ w) ∨ (b j = 1 ∧ w ≤ 0)) ∧
  ((c j = 1 ∧ 0 ≤ h) ∨ (c j = -1 ∧ h ≤ 0))

lemma brR (v : ℝ) (r : Fin 4) : (∀ l, f l * v ≤ f r * v) ↔ ORow v r := by
  fin_cases r <;>
    simp (config := { decide := true })
      [Fin.forall_fin_succ, f, R, mass, Pi.single_apply, ORow]

lemma brC (w h : ℝ) (j : Fin 4) :
    (∀ l, -b l * w + c l * h ≤ -b j * w + c j * h) ↔ OCol w h j := by
  fin_cases j <;>
    simp (config := { decide := true })
      [Fin.forall_fin_succ, b, c, B, C, A, mass, Pi.single_apply, OCol]
      <;> grind

def Best (α : ℝ) (x : X) (a : Act) :=
  ∀ (i : Fin 2) (l : Fin 4), resp α x i l ≤ resp α x i (a i)

lemma best_iff (α : ℝ) (z : St) (a : Act) :
    Best α z.2 a ↔ ORow (V α z) (a 0) ∧ OCol (W z) (H z) (a 1) := by
  rw [Best, Fin.forall_fin_two, ← brR, ← brC]
  constructor
  · rintro ⟨h, g⟩
    constructor
    · intro l
      have e := mul_le_mul_of_nonneg_left (h l) (tp z).le
      rw [pr, pr] at e
      unfold V
      linarith only [e]
    · intro l
      have e := mul_le_mul_of_nonneg_left (g l) (tp z).le
      rw [pc, pc] at e
      unfold W H
      linarith only [e]
  · rintro ⟨h, g⟩
    constructor
    · intro l
      rw [pr, pr, ← mul_le_mul_iff_right₀ (tp z)]
      unfold V at h
      linarith only [h l]
    · intro l
      rw [pc, pc, ← mul_le_mul_iff_right₀ (tp z)]
      unfold W H at g
      linarith only [g l]

def Update (z z' : St) (a : Act) : Prop :=
  ∀ (i : Fin 2) (l : Fin 4), (z'.2 i).val l =
    (T z * (z.2 i).val l + if l = a i then 1 else 0) / ((z.1 : ℝ) + 2)

def Step (α : ℝ) (z z' : St) : Prop :=
  z'.1 = z.1 + 1 ∧ ∃ a, Best α z.2 a ∧ Update z z' a

lemma path_iff (α : ℝ) (x : ℕ → X) :
    IsPath (game α) x ↔ ∀ k : ℕ, Step α (k,x k) (k+1,x (k+1)) := by
  change (∀ k : ℕ, ∃ a : Act, ∀ i : Fin 2, (∀ l, resp α (x k) i l ≤ resp α (x k) i (a i)) ∧
    ∀ l, (x (k+1) i).val l =
      (((k : ℝ)+1)*(x k i).val l + if l = a i then 1 else 0) / ((k : ℝ)+2)) ↔ _
  simp only [Step, Best, Update, T, forall_and, true_and]

structure Move (α : ℝ) (z z' : St) (r j : Fin 4) : Prop where
  row : ORow (V α z) r
  col : OCol (W z) (H z) j
  v : V α z' = V α z + (b j - α)
  w : W z' = W z + s r
  h : H z' = H z + d r
  y : Y z' = Y z + plus j
  t : T z' = T z + 1

variable {α : ℝ} {z z' : St}

lemma movement {a : Act} (ht : z'.1 = z.1 + 1) (hb : Best α z.2 a)
    (hu : Update z z' a) : Move α z z' (a 0) (a 1) := by
  have tt : T z' = T z + 1 := by simp [T, ht, add_assoc]
  have co (i : Fin 2) (l : Fin 4) : T z' * (z'.2 i).val l =
      T z * (z.2 i).val l + (mass (a i)).val l := by
    rw [hu, show T z' = (z.1 : ℝ) + 2 by rw [tt]; unfold T; ring,
      mul_div_cancel₀ _ (by positivity)]
    simp [mass, Pi.single_apply]
  obtain ⟨hr,hc⟩ := (best_iff α z a).mp hb
  refine ⟨hr, hc, ?_, ?_, ?_, ?_, tt⟩
  · unfold V b B
    rw [mul_sub, mul_sub (T z), mul_add, co, co]
    rw [tt]
    ring
  · unfold W s S
    simp only [mul_sub, co]
    ring
  · unfold H d D
    simp only [mul_sub, co]
    ring
  · unfold Y plus A
    simp only [mul_add, co]
    ring

lemma Step.move (hz : Step α z z') : ∃ r j, Move α z z' r j := by
  obtain ⟨ht,a,hb,hu⟩ := hz
  exact ⟨_, _, movement ht hb hu⟩

lemma take_step (r j : Fin 4) (hr : ORow (V α z) r) (hc : OCol (W z) (H z) j) :
    ∃ z', Step α z z' ∧ Move α z z' r j := by
  let a : Act := ![r,j]
  have hb := (best_iff α z a).mpr ⟨hr,hc⟩
  let u (i : Fin 2) (l : Fin 4) :=
    (T z * (z.2 i).val l + (mass (a i)).val l) / ((z.1 : ℝ) + 2)
  have hu (i : Fin 2) : u i ∈ stdSimplex ℝ (Fin 4) := by
    constructor
    · intro l
      exact div_nonneg (add_nonneg (mul_nonneg (tp z).le ((z.2 i).property.1 l))
        ((mass (a i)).property.1 l)) (by positivity)
    · unfold u
      rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
        (z.2 i).property.2, (mass (a i)).property.2, div_eq_iff (by positivity)]
      unfold T
      ring
  let z' : St := (z.1+1, fun i ↦ ⟨u i, hu i⟩)
  have he : Update z z' a := by
    intro i l
    simp [z', u, mass, Pi.single_apply]
  exact ⟨z', ⟨rfl,a,hb,he⟩, movement rfl hb he⟩

def Nash (α : ℝ) (x : X) := ∀ (i : Fin 2) (m : Mix), ev α (Function.update x i m) i ≤ ev α x i

lemma nash_iff (α : ℝ) (x : X) : IsNash (game α) x ↔ Nash α x := Iff.rfl

lemma nash_zero (x : X) (hv : B (x 1) = α) (hw : S (x 0) = 0) (hd : D (x 0) = 0) :
    Nash α x := by
  intro i m
  fin_cases i
  · simp [row, Function.update, hv]
  · simp [col, Function.update, hw, hd]

lemma nash_neg {x : X} (hn : Nash α x) (hd : D (x 0) < 0) : A (x 1) ≤ 0 := by
  have h1 := hn 1 (mass 1)
  have h3 := hn 1 (mass 3)
  simp (config := { decide := true }) [col, Function.update, C, B, A, mass] at h1 h3
  have h0 := (x 1).property.1
  have hb : 0 ≤ B (x 1) := add_nonneg (h0 2) (h0 3)
  have hb' : 0 ≤ 1 - B (x 1) := by unfold B; linarith [total (x 1), h0 0, h0 1]
  unfold B at hb hb'
  by_contra! h
  unfold A at h
  nlinarith [mul_le_mul_of_nonneg_left h1 hb', mul_le_mul_of_nonneg_left h3 hb,
    mul_neg_of_pos_of_neg h hd]

end FictitiousPlay.FourByFour

end

/- ## A bound on the two scores that determine the primary best responses -/

open Filter Set Topology
noncomputable section
namespace FictitiousPlay.FourByFour
set_option maxHeartbeats 1200000

structure Orbit (α : ℝ) where
  v : ℕ → ℝ
  w : ℕ → ℝ
  p : ℕ → ℝ
  q : ℕ → ℝ
  pv : ∀ k, (p k = 1 ∧ 0 ≤ v k) ∨ (p k = -1 ∧ v k ≤ 0)
  qw : ∀ k, (q k = α ∧ 0 ≤ w k) ∨ (q k = α - 1 ∧ w k ≤ 0)
  dv : ∀ k, v (k+1) = v k - q k
  dw : ∀ k, w (k+1) = w k + p k

namespace Orbit

variable {α : ℝ} (o : Orbit α) (hα : α ∈ Ioo (0 : ℝ) 1)

def E (k : ℕ) := o.p k * o.v k + o.q k * o.w k

lemma max_score (k : ℕ) {p q : ℝ} (hp : p = 1 ∨ p = -1)
    (hq : q = α ∨ q = α - 1) : p * o.v k + q * o.w k ≤ o.E k := by
  unfold E
  apply add_le_add
  · rcases o.pv k with ⟨e,h⟩|⟨e,h⟩ <;> rcases hp with rfl|rfl <;> rw [e] <;> linarith
  · rcases o.qw k with ⟨e,h⟩|⟨e,h⟩ <;> rcases hq with rfl|rfl <;> rw [e] <;> linarith

lemma one_step (k : ℕ) :
    o.E (k+1) ≤ o.E k + o.q (k+1) * o.p k - o.p (k+1) * o.q k := by
  have h := o.max_score k ((o.pv (k+1)).imp And.left And.left)
    ((o.qw (k+1)).imp And.left And.left)
  unfold E at *
  rw [o.dv, o.dw]
  linarith

lemma pb (k : ℕ) : |o.p k| ≤ 1 := by
  rcases o.pv k with ⟨h,_⟩|⟨h,_⟩ <;> simp [h]

include hα
lemma qb (k : ℕ) : |o.q k| ≤ 1 := by
  rcases o.qw k with ⟨h,_⟩|⟨h,_⟩ <;> rw [abs_le] <;> constructor <;> linarith [hα.1,hα.2]

lemma cross (k l : ℕ) : |o.p k * o.q l| ≤ 1 := by
  rw [abs_mul]
  calc
    |o.p k| * |o.q l| ≤ 1 * |o.q l| := mul_le_mul_of_nonneg_right (o.pb k) (abs_nonneg _)
    _ ≤ 1 := by simpa using o.qb hα l

lemma bounds (n d : ℕ) : |o.v (n+d) - o.v n| ≤ d ∧ |o.w (n+d) - o.w n| ≤ d ∧
    o.E (n+d) ≤ o.E n + 2 * d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Nat.cast_succ, o.dv, o.dw, abs_le, abs_le]
    obtain ⟨hv, hw, he⟩ := ih
    rw [abs_le] at hv hw
    have hu := abs_le.mp (o.qb hα (n+d))
    have ht := abs_le.mp (o.pb (n+d))
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
    linarith only [he, o.one_step (n+d), (abs_le.mp (o.cross hα (n+d) (n+d+1))).2,
      (abs_le.mp (o.cross hα (n+d+1) (n+d))).1]

lemma below (k : ℕ) : |o.v k| ≤ o.E k ∧ α * o.w k ≤ o.E k ∧
    (α - 1) * o.w k ≤ o.E k := by
  have hv : 0 ≤ o.p k * o.v k := by
    rcases o.pv k with ⟨e,h⟩|⟨e,h⟩ <;> rw [e] <;> linarith
  have hw : 0 ≤ o.q k * o.w k := by
    rcases o.qw k with ⟨e,h⟩|⟨e,h⟩
    · rw [e]; exact mul_nonneg hα.1.le h
    · rw [e]; exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hα.2]) h
  have hp := (o.pv k).imp And.left And.left
  have hq := (o.qw k).imp And.left And.left
  rw [abs_le]
  exact ⟨⟨by linarith [o.max_score k (Or.inr rfl) hq],
    by linarith [o.max_score k (Or.inl rfl) hq]⟩,
    by linarith [o.max_score k hp (Or.inl rfl)], by linarith [o.max_score k hp (Or.inr rfl)]⟩

/-- One maximum stays on a fixed linear piece over a high-energy block.
The remaining increments telescope, including when there are ties. -/
lemma block (n L : ℕ) (hi : 2 * (L : ℝ) < o.E n) : o.E (n+L) ≤ o.E n + 2 := by
  have disj : (∀ i ≤ L, o.p (n+i) = o.p n) ∨ (∀ i ≤ L, o.q (n+i) = o.q n) := by
    have high : (L : ℝ) < |o.v n| ∨ (L : ℝ) < |o.w n| := by
      by_contra! h
      have aux {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ L) : u*v ≤ L := by
        apply (le_abs_self _).trans
        rw [abs_mul]
        simpa using mul_le_mul hu hv (abs_nonneg _) zero_le_one
      unfold E at hi
      linarith [aux (o.pb n) h.1, aux (o.qb hα n) h.2]
    rcases high with h|h
    · left
      intro i hi'
      have b := abs_le.mp ((o.bounds hα n i).1.trans (Nat.cast_le.mpr hi'))
      rcases lt_abs.mp h with h|h <;> rcases o.pv n with h1|h1 <;>
        rcases o.pv (n+i) with h2|h2 <;> grind
    · right
      intro i hi'
      have b := abs_le.mp ((o.bounds hα n i).2.1.trans (Nat.cast_le.mpr hi'))
      rcases lt_abs.mp h with h|h <;> rcases o.qw n with h1|h1 <;>
        rcases o.qw (n+i) with h2|h2 <;> grind
  suffices ∃ F : ℕ → ℝ, (∀ i, |F i| ≤ 1) ∧
      ∀ i < L, o.E (n+i+1) ≤ o.E (n+i) + F (i+1) - F i by
    obtain ⟨F,hF,hs⟩ := this
    have aux (i : ℕ) (h : i ≤ L) : o.E (n+i) ≤ o.E n + F i - F 0 := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [← Nat.add_assoc]
        linarith [ih (by omega), hs i h]
    linarith [aux L le_rfl, (abs_le.mp (hF L)).2, (abs_le.mp (hF 0)).1]
  rcases disj with h|h
  · refine ⟨fun i ↦ o.p n * o.q (n+i), fun _ ↦ o.cross hα _ _, ?_⟩
    intro i hi'
    have e := o.one_step (n+i)
    rw [h i hi'.le, Nat.add_assoc, h (i+1) hi'] at e
    simp only [Nat.add_assoc]; linarith
  · refine ⟨fun i ↦ -(o.p (n+i) * o.q n), fun i ↦ by rw [abs_neg]; exact o.cross hα _ _, ?_⟩
    intro i hi'
    have e := o.one_step (n+i)
    rw [h i hi'.le, Nat.add_assoc, h (i+1) hi'] at e
    simp only [Nat.add_assoc]; linarith

lemma sublinear (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ k : ℕ in atTop, o.E k ≤ δ * (k + 1 : ℝ) := by
  obtain ⟨L,hL⟩ := exists_nat_gt (2 / (δ / 2))
  have h : 2 < (L : ℝ) * (δ / 2) := (div_lt_iff₀ (by positivity)).mp hL
  have hl : 0 < L := by
    by_contra! hn
    rw [show L = 0 by omega] at h
    norm_num at h
  have he := (abs_nonneg _).trans (o.below hα 0).1
  have aux (k : ℕ) : o.E k ≤ o.E 0 + 4 * L + (δ / 2) * k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      have h0 : 0 ≤ δ * k := by positivity
      by_cases hk : k < L
      · have e := (o.bounds hα 0 k).2.2
        rw [zero_add] at e
        linarith [show (k : ℝ) < L by exact_mod_cast hk]
      · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hk)
        rw [Nat.add_comm, Nat.cast_add]
        by_cases high : 2 * (L : ℝ) < o.E n
        · linarith [o.block hα n L high, ih n (by omega)]
        · push_cast at h0
          linarith [(o.bounds hα n L).2.2]
  obtain ⟨N,hN⟩ := exists_nat_gt ((o.E 0 + 4 * L) / (δ / 2))
  filter_upwards [eventually_ge_atTop N] with k hk
  have ht := (div_lt_iff₀ (by positivity : (0 : ℝ) < δ / 2)).mp
    (hN.trans_le (Nat.cast_le.mpr hk))
  linarith [aux k]

end Orbit

end FictitiousPlay.FourByFour

end

/- ## Universal convergence for irrational parameters -/

open Filter Set Topology
noncomputable section
namespace FictitiousPlay.FourByFour
set_option maxHeartbeats 1200000

def gap (x y : X) : ℝ :=
  Real.sqrt (∑ i : Fin 2, ∑ j : Fin 4, ((x i).val j - (y i).val j)^2)

lemma universal_iff (α : ℝ) : UniversallyConvergent (game α) ↔
    ∀ x : ℕ → X, IsPath (game α) x → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ k in atTop, ∃ y : X, Nash α y ∧ gap (x k) y < ε := Iff.rfl

@[fun_prop] lemma coord (i : Fin 2) (j : Fin 4) :
    Continuous (fun z : X ↦ (z i).val j) :=
  (continuous_apply j).comp (continuous_subtype_val.comp (continuous_apply i))

lemma sublimit {α : ℝ} (x : ℕ → X) (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
    |B (x k 1) - α| < ε ∧ |S (x k 0)| < ε ∧ |D (x k 0)| < ε) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ k in atTop, ∃ y : X, Nash α y ∧ gap (x k) y < ε := by
  by_contra hbad
  obtain ⟨f,hf,hno⟩ := extraction_of_frequently_atTop (not_eventually.mp hbad)
  obtain ⟨y,g,hg,hy⟩ := CompactSpace.tendsto_subseq (x ∘ f)
  have hlim : Tendsto (x ∘ (f ∘ g)) atTop (𝓝 y) := hy
  have ht := hf.tendsto_atTop.comp hg.tendsto_atTop
  have aux (F : X → ℝ) (hc : Continuous F)
      (h0 : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, |F (x k)| < δ) : F y = 0 := by
    apply tendsto_nhds_unique ((hc.tendsto _).comp hlim)
    refine Tendsto.comp (g := F ∘ x) ?_ ht
    exact Metric.tendsto_nhds.mpr fun δ hδ ↦ by simpa [Real.dist_eq] using h0 δ hδ
  have hv := aux (fun y ↦ B (y 1) - α) (by unfold B; fun_prop)
    (fun δ hδ ↦ (h δ hδ).mono fun _ hk ↦ hk.1)
  have hw := aux (fun y ↦ S (y 0)) (by unfold S; fun_prop)
    (fun δ hδ ↦ (h δ hδ).mono fun _ hk ↦ hk.2.1)
  have hd := aux (fun y ↦ D (y 0)) (by unfold D; fun_prop)
    (fun δ hδ ↦ (h δ hδ).mono fun _ hk ↦ hk.2.2)
  have cg : Continuous (fun z ↦ gap z y) := by unfold gap; fun_prop
  have q := ((cg.tendsto y).comp hlim).eventually
    (gt_mem_nhds (show gap y y < ε by simpa [gap] using he))
  obtain ⟨k,hk⟩ := q.exists
  exact hno (g k) ⟨y, nash_zero y (sub_eq_zero.mp hv) hw hd, hk⟩

lemma small_const (a δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, a < δ * (k + 1 : ℝ) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (a / δ)
  filter_upwards [eventually_ge_atTop N] with k hk
  rw [mul_comm, ← div_lt_iff₀ hδ]
  exact hN.trans (lt_add_of_le_of_pos (Nat.cast_le.mpr hk) zero_lt_one)

theorem irrational_converges {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hi : Irrational α) :
    UniversallyConvergent (game α) := by
  rw [universal_iff]
  intro x hx
  let z : ℕ → St := fun k ↦ (k, x k)
  choose r j hm using fun k ↦ ((path_iff α x).mp hx k).move
  have hp (k : ℕ) :
      (s (r k) = 1 ∧ 0 ≤ V α (z k)) ∨ (s (r k) = -1 ∧ V α (z k) ≤ 0) := by
    have hr : ORow (V α (z k)) (r k) := (hm k).row
    unfold ORow at hr
    generalize r k = a at *
    fin_cases a <;> simp (config := {decide := true}) [s, S, mass] at hr ⊢ <;> grind
  have hq (k : ℕ) :
      (α - b (j k) = α ∧ 0 ≤ W (z k)) ∨ (α - b (j k) = α - 1 ∧ W (z k) ≤ 0) := by
    rcases (hm k).col.1 with ⟨e,g⟩|⟨e,g⟩
    · exact Or.inl ⟨by rw [e,sub_zero],g⟩
    · exact Or.inr ⟨by rw [e],g⟩
  let o : Orbit α :=
    { v := V α ∘ z
      w := W ∘ z
      p := s ∘ r
      q := fun k ↦ α - b (j k)
      pv := hp
      qw := hq
      dv := fun k ↦ by
        simp only [Function.comp_apply, z, (hm k).v]
        ring
      dw := fun k ↦ (hm k).w }
  have hu : ∀ᶠ k : ℕ in atTop, frequency x k ≠ α := by
    by_cases ht : ∃ l, frequency x l = α
    · obtain ⟨l,hl⟩ := ht
      filter_upwards [eventually_gt_atTop l] with k hk using fun h ↦
        hk.ne (unique_hit hx hi hl h)
    · exact Eventually.of_forall fun k hk ↦ ht ⟨k,hk⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hu
  have freeze (k : ℕ) (hk : N ≤ k) : H (z k) = H (z N) := by
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have hn : V α (z k) ≠ 0 := mul_ne_zero (tp _).ne' (sub_ne_zero.mpr (hN k hk))
      have hr : ORow (V α (z k)) (r k) := (hm k).row
      have hh : H (z (k+1)) = H (z k) + d (r k) := (hm k).h
      have hr' : r k = 0 ∨ r k = 1 := by unfold ORow at hr; grind
      rcases hr' with e|e <;> rw [hh, ih, e] <;> simp (config := {decide := true}) [d,D,mass]
  apply sublimit
  intro ε he
  let δ := min (ε / 2) (min (α * ε / 2) ((1 - α) * ε / 2))
  obtain ⟨ha,hb⟩ := hα
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [o.sublinear ⟨ha,hb⟩ δ hd, eventually_ge_atTop N,
    small_const |H (z N)| ε he] with k hk hn ht
  have tt := tp (z k)
  have h1 : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have h2 : δ < α * ε := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _))
    (by nlinarith)
  have h3 : δ < (1-α) * ε := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _))
    (by nlinarith)
  have le : o.E k ≤ δ * T (z k) := hk
  obtain ⟨hv,hw,hw'⟩ := o.below ⟨ha,hb⟩ k
  change |T (z k) * (B (x k 1) - α)| ≤ _ at hv
  change α * (T (z k) * S (x k 0)) ≤ _ at hw
  change (α-1) * (T (z k) * S (x k 0)) ≤ _ at hw'
  have hh : |H (z k)| < ε * T (z k) := (freeze k hn).symm ▸ ht
  change |T (z k) * D (x k 0)| < _ at hh
  rw [abs_mul, abs_of_pos tt] at hv hh
  refine ⟨?_, abs_lt.mpr ⟨?_,?_⟩, ?_⟩
  · apply (mul_lt_mul_iff_right₀ tt).mp
    linarith [mul_lt_mul_of_pos_right h1 tt]
  · apply (mul_lt_mul_iff_right₀ (mul_pos (sub_pos.mpr hb) tt)).mp
    linarith [mul_lt_mul_of_pos_right h3 tt]
  · apply (mul_lt_mul_iff_right₀ (mul_pos ha tt)).mp
    linarith [mul_lt_mul_of_pos_right h2 tt]
  · apply (mul_lt_mul_iff_right₀ tt).mp
    linarith

end FictitiousPlay.FourByFour

end

/- ## Joining finite pieces of a legal path -/

open Filter Set Topology
noncomputable section
namespace FictitiousPlay.FourByFour
set_option maxHeartbeats 1200000

abbrev Reach (α : ℝ) := Relation.ReflTransGen (Step α)

lemma gap_coord (x y : X) (i : Fin 2) (j : Fin 4) :
    |(x i).val j - (y i).val j| ≤ gap x y := by
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  apply le_trans (b := ∑ l : Fin 4, ((x i).val l - (y i).val l)^2)
  · exact Finset.single_le_sum (f := fun l ↦ ((x i).val l - (y i).val l)^2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  · exact Finset.single_le_sum (f := fun r ↦ ∑ l : Fin 4, ((x r).val l - (y r).val l)^2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

/-- Both coordinates have a fixed margin away from the Nash conditions. -/
def Bad (δ : ℝ) (z : St) : Prop := D (z.2 0) ≤ -δ ∧ δ ≤ A (z.2 1)

lemma far {δ α : ℝ} {z : St} (hz : Bad δ z) (y : X) (hy : Nash α y) :
    ¬ gap z.2 y < δ / 2 := by
  intro h
  have g (i : Fin 2) (j : Fin 4) := abs_lt.mp ((gap_coord z.2 y i j).trans_lt h)
  have hn : D (y 0) < 0 := by
    have d := hz.1
    unfold D at *
    linarith [g 0 2, g 0 3]
  have h1 := nash_neg hy hn
  have h2 := hz.2
  unfold A at h1 h2
  linarith [g 1 0, g 1 2]

/-- A path can visit bad states infinitely often if every reset state admits
another excursion with a bad visit and a subsequent reset. -/
lemma excursions {α δ : ℝ} (hd : 0 < δ) (Reset : St → Prop)
    (sep : ∀ z, Reset z → ¬ Bad δ z)
    (start : ∃ u z, u.1 = 0 ∧ Reach α u z ∧ Reset z)
    (loop : ∀ z, Reset z → ∃ b t, Reach α z b ∧ Bad δ b ∧ Reach α b t ∧ Reset t) :
    ¬ UniversallyConvergent (game α) := by
  classical
  let goal (b : St) := Bad δ b ∧ ∃ t, Reach α b t ∧ Reset t
  let P (z : St) (k : ℕ) := ∃ b, Reach α z b ∧ goal b ∧ b.1 = k
  let Live (z : St) := ∃ k, P z k
  have live_of (u z : St) (h : Reach α u z) (hz : Reset z) : Live u := by
    obtain ⟨b,t,hb,bad,hr,r⟩ := loop z hz
    exact ⟨b.1,b,h.trans hb,⟨bad,t,hr,r⟩,rfl⟩
  let idx (z : Subtype Live) := Nat.find z.property
  have next (z : Subtype Live) : ∃ y : Subtype Live, Step α z.val y.val ∧
      (¬ Bad δ z.val → idx y ≤ idx z) := by
    obtain ⟨b,hb,hg,he⟩ := Nat.find_spec z.property
    rcases hb.cases_head with h|⟨v,hv,r⟩
    · subst b
      obtain ⟨bad,t,hr,ht⟩ := hg
      rcases hr.cases_head with e|⟨v,hv,r⟩
      · exact (sep t ht (e ▸ bad)).elim
      · exact ⟨⟨v,live_of v t r ht⟩,hv,fun h ↦ (h bad).elim⟩
    · have hp : P v (idx z) := ⟨b,r,hg,he⟩
      exact ⟨⟨v,idx z,hp⟩,hv,fun _ ↦ Nat.find_min' _ hp⟩
  choose f hf using next
  obtain ⟨u,t,hu,hr,ht⟩ := start
  let w : ℕ → Subtype Live := fun k ↦ f^[k] ⟨u,live_of u t hr ht⟩
  have hw (k : ℕ) : w (k+1) = f (w k) := Function.iterate_succ_apply' f k _
  have hs (k : ℕ) : Step α (w k).val (w (k+1)).val := by rw [hw]; exact (hf _).1
  have time (k : ℕ) : (w k).val.1 = k := by
    induction k with
    | zero => exact hu
    | succ k ih => rw [(hs k).1, ih]
  let x : ℕ → X := fun k ↦ (w k).val.2
  have path : IsPath (game α) x := by
    apply (path_iff _ _).mpr
    intro k
    have eq (i : ℕ) : (i,x i) = (w i).val := Prod.ext (time i).symm rfl
    rw [eq,eq]
    exact hs k
  intro hu'
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((universal_iff _).mp hu' x path (δ/2) (by positivity))
  have bound (k : ℕ) (hk : N ≤ k) : idx (w k) ≤ idx (w N) := by
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      obtain ⟨y,hy,hy'⟩ := hN k hk
      rw [hw]
      exact ((hf _).2 (fun bad ↦ far bad y hy hy')).trans ih
  let K := N + idx (w N) + 1
  obtain ⟨b,hb,_,e⟩ := Nat.find_spec (w K).property
  have times {v v' : St} (h : Reach α v v') : v.1 ≤ v'.1 := by
    induction h with
    | refl => exact le_rfl
    | tail _ h ih => rw [h.1]; omega
  have hle : K ≤ idx (w K) := (time K).symm.le.trans ((times hb).trans e.le)
  have := hle.trans (bound K (by unfold K; omega))
  unfold K at this
  omega

end FictitiousPlay.FourByFour

end

/- ## Finite legal segments in scaled coordinates -/

open Filter Set Topology
noncomputable section
namespace FictitiousPlay.FourByFour
set_option maxHeartbeats 1200000

structure Board where
  p : ℕ
  r : ℕ
  hp : 0 < p
  hr : 0 < r

namespace Board
variable (m : Board)
def q : ℝ := (m.p : ℝ) + m.r
def a := m.p / m.q
def rad : ℝ := (m.p : ℝ) * m.r
def len : ℝ := 2 * m.q
lemma pp : 0 < (m.p : ℝ) := by exact_mod_cast m.hp
lemma rp : 0 < (m.r : ℝ) := by exact_mod_cast m.hr
lemma qp : 0 < m.q := add_pos m.pp m.rp
lemma qmul : m.q * m.a = m.p := mul_div_cancel₀ _ m.qp.ne'

def At (z : St) (v w h : ℝ) := m.q * V m.a z = v ∧ W z = w ∧ H z = h

def Route (v w h v' w' h' dur gain : ℝ) : Prop :=
  ∀ z, m.At z v w h → ∃ y, Reach m.a z y ∧ m.At y v' w' h' ∧
    T y = T z + dur ∧ Y y = Y z + gain

variable {m} {v w h v' w' h' v'' w'' h'' t t' t'' g g' g'' : ℝ}
lemma Route.join (e : m.Route v w h v' w' h' t g) (e' : m.Route v' w' h' v'' w'' h'' t' g')
    (ht : t + t' = t'') (hg : g + g' = g'') : m.Route v w h v'' w'' h'' t'' g'' := by
  intro z hz
  obtain ⟨y,hy,hey,h1,h2⟩ := e z hz
  obtain ⟨x,hx,hex,h3,h4⟩ := e' y hey
  exact ⟨x,hy.trans hx,hex,by linarith,by linarith⟩

lemma still (m : Board) (v w h : ℝ) : m.Route v w h v w h 0 0 :=
  fun z hz ↦ ⟨z,.refl,hz,by ring,by ring⟩

def Ready (m : Board) (v w h : ℝ) : Prop :=
  ∃ u z : St, u.1 = 0 ∧ Reach m.a u z ∧ m.At z v w h

lemma Ready.go (start : m.Ready v w h) (e : m.Route v w h v' w' h' t g) :
    m.Ready v' w' h' := by
  obtain ⟨u,z,hu,hz,h⟩ := start
  obtain ⟨y,hy,hey,_⟩ := e z h
  exact ⟨u,y,hu,hz.trans hy,hey⟩

/-- Play the same action pair for a prescribed number of steps. -/
lemma leg (n : ℕ) (i j : Fin 4) (dv dw dh dy : ℝ)
    (ev : m.q * b j - m.p = dv) (ew : s i = dw) (eh : d i = dh) (ey : plus j = dy)
    (legal : ∀ l : ℕ, l < n → ORow (v + l * dv) i ∧ OCol (w + l * dw) (h + l * dh) j)
    (endV : v + n * dv = v') (endW : w + n * dw = w') (endH : h + n * dh = h')
    (dur : (n : ℝ) = t) (gain : n * dy = g) : m.Route v w h v' w' h' t g := by
  suffices ∀ k : ℕ, k ≤ n → m.Route v w h (v + k * dv) (w + k * dw) (h + k * dh) k (k * dy) by
    rw [← endV, ← endW, ← endH, ← gain, ← dur]
    exact this n le_rfl
  intro k hk
  induction k with
  | zero => simpa using m.still v w h
  | succ k ih =>
    intro z hz
    obtain ⟨y,hy,⟨yv,yw,yh⟩,yt,yy⟩ := ih (by omega) z hz
    obtain ⟨hr,hc⟩ := legal k hk
    rw [← yv, ORow, ← mul_zero m.q, mul_le_mul_iff_right₀ m.qp,
      mul_le_mul_iff_right₀ m.qp] at hr
    rw [← yw, ← yh] at hc
    obtain ⟨x,hx,e⟩ := take_step i j hr hc
    refine ⟨x,hy.tail hx,⟨?_,?_,?_⟩,?_,?_⟩
    · rw [e.v, mul_add, yv, mul_sub, m.qmul, ev, Nat.cast_succ]; ring
    · rw [e.w, yw, ew, Nat.cast_succ]; ring
    · rw [e.h, yh, eh, Nat.cast_succ]; ring
    · rw [e.t, yt, Nat.cast_succ]; ring
    · rw [e.y, yy, ey, Nat.cast_succ]; ring

end Board

end FictitiousPlay.FourByFour

end

/- ## Reaching the first period from weight one -/

open Filter Set Topology
noncomputable section
namespace FictitiousPlay.FourByFour
set_option maxHeartbeats 1200000

namespace Board
variable (m : Board)

def Peak (v : ℝ) := m.Ready v 0 0

def mix (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (j l : Fin 4) : Mix :=
  ⟨t • (mass j).val + (1-t) • (mass l).val,
    convex_stdSimplex ℝ (Fin 4) (mass j).property (mass l).property ht.1
      (sub_nonneg.mpr ht.2) (by ring)⟩

lemma small {v : ℝ} (lo : -(m.p : ℝ) ≤ v) (hi : v ≤ m.r) : m.Peak v := by
  let t := (v + m.p) / m.q
  have ht : t ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (by linarith) m.qp.le, (div_le_iff₀ m.qp).mpr ?_⟩
    unfold q; linarith
  let x := mix (1/2) (by constructor <;> norm_num) 0 1
  let y := mix t ht 2 0
  have hs : S x = 0 := by norm_num [S,x,mix,mass,Pi.single_apply, Fin.ext_iff]
  have hd : D x = 0 := by norm_num [D,x,mix,mass,Pi.single_apply, Fin.ext_iff]
  have hb : B y = t := by simp (config := {decide := true}) [B,y,mix,mass]
  let z : St := (0,![x,y])
  refine ⟨z,z,rfl,.refl,?_,?_,?_⟩
  · change m.q * (((0 : ℕ) + 1 : ℝ) * (B y - m.a)) = v
    simp only [Nat.cast_zero,zero_add,one_mul,hb,mul_sub,m.qmul]
    unfold t
    rw [mul_div_cancel₀ _ m.qp.ne']
    ring
  · change T z * S x = 0
    rw [hs, mul_zero]
  · change T z * D x = 0
    rw [hd, mul_zero]

lemma row0 {v : ℝ} (h : 0 ≤ v) : ORow v 0 := ⟨Or.inr rfl, Or.inl h⟩
lemma row1 {v : ℝ} (h : v ≤ 0) : ORow v 1 := ⟨Or.inl h, Or.inr rfl⟩

lemma col0 {w : ℝ} (h : 0 ≤ w) : OCol w 0 0 := by
  simp (config := {decide := true}) [OCol,b,c,B,C,A,mass,h]; norm_num

lemma col2 {w : ℝ} (h : w ≤ 0) : OCol w 0 2 := by
  simp (config := {decide := true}) [OCol,b,c,B,C,A,mass,h]; norm_num

lemma dv0 : m.q * b 0 - m.p = -(m.p : ℝ) := by
  simp (config := {decide := true}) [b,B,mass]

lemma dv2 : m.q * b 2 - m.p = m.r := by
  simp (config := {decide := true}) [b,B,mass,q]

lemma row0_data : s 0 = 1 ∧ d 0 = 0 := by
  simp (config := {decide := true}) [s,d,S,D,mass]
lemma row1_data : s 1 = -1 ∧ d 1 = 0 := by
  simp (config := {decide := true}) [s,d,S,D,mass]

lemma swing_pos (k : ℕ) (u : ℝ) (hu : 0 ≤ u) (hu' : u < m.r)
    (start : m.Peak (-(((k : ℝ)+1) * m.r - u)) ∨
      (m.q ≤ ((k : ℝ)+1) * m.r - u ∧ m.Peak (-(((k : ℝ)+1) * m.r - u - m.q)))) :
    m.Peak ((((k : ℝ)+1) * m.r + u)) := by
  have base : m.Ready ((u - (k : ℝ) * m.r)) (-1) 0 := by
    rcases start with h|⟨hq,h⟩
    · apply Ready.go h (t := 1) (g := plus 2)
      apply leg 1 1 2 m.r (-1) 0 (plus 2) m.dv2 row1_data.1 row1_data.2 rfl
      · intro l hl
        have he : l = 0 := by omega
        subst l
        simp only [Nat.cast_zero,zero_mul,add_zero]
        exact ⟨row1 (by nlinarith [m.rp]), col2 le_rfl⟩
      all_goals push_cast; ring
    · apply Ready.go h (t := 1) (g := plus 0)
      apply leg 1 1 0 (-(m.p : ℝ)) (-1) 0 (plus 0) m.dv0 row1_data.1 row1_data.2 rfl
      · intro l hl
        have he : l = 0 := by omega
        subst l
        simp only [Nat.cast_zero,zero_mul,add_zero]
        exact ⟨row1 (by linarith), col0 le_rfl⟩
      all_goals try unfold q
      all_goals push_cast; ring
  have mid : m.Ready (u) (-((k : ℝ)+1)) 0 := by
    apply base.go (t := k) (g := k * plus 2)
    apply leg k 1 2 m.r (-1) 0 (plus 2) m.dv2 row1_data.1 row1_data.2 rfl
    · intro l hl
      have he : (l : ℝ) + 1 ≤ k := by exact_mod_cast hl
      rw [mul_zero,add_zero]
      exact ⟨row1 (by nlinarith [mul_le_mul_of_nonneg_right he m.rp.le]),
        col2 (by linarith [Nat.cast_nonneg (α := ℝ) l])⟩
    all_goals ring
  apply mid.go (t := ((k : ℝ)+1)) (g := ((k : ℝ)+1) * plus 2)
  apply leg (k+1) 0 2 m.r 1 0 (plus 2) m.dv2 row0_data.1 row0_data.2 rfl
  · intro l hl
    have he : (l : ℝ) < k + 1 := by exact_mod_cast hl
    rw [mul_zero,add_zero]
    exact ⟨row0 (by nlinarith [m.rp]), col2 (by linarith)⟩
  all_goals push_cast; ring

lemma swing_neg (k : ℕ) (u : ℝ) (hu : 0 ≤ u) (hu' : u < m.p)
    (start : m.Peak ((((k : ℝ)+1) * m.p - u)) ∨
      (m.q ≤ ((k : ℝ)+1) * m.p - u ∧ m.Peak ((((k : ℝ)+1) * m.p - u - m.q)))) :
    m.Peak (-(((k : ℝ)+1) * m.p + u)) := by
  have base : m.Ready (-(u - (k : ℝ) * m.p)) 1 0 := by
    rcases start with h|⟨hq,h⟩
    · apply Ready.go h (t := 1) (g := plus 0)
      apply leg 1 0 0 (-(m.p : ℝ)) 1 0 (plus 0) m.dv0 row0_data.1 row0_data.2 rfl
      · intro l hl
        have he : l = 0 := by omega
        subst l
        simp only [Nat.cast_zero,zero_mul,add_zero]
        exact ⟨row0 (by nlinarith [m.pp]), col0 le_rfl⟩
      all_goals push_cast; ring
    · apply Ready.go h (t := 1) (g := plus 2)
      apply leg 1 0 2 m.r 1 0 (plus 2) m.dv2 row0_data.1 row0_data.2 rfl
      · intro l hl
        have he : l = 0 := by omega
        subst l
        simp only [Nat.cast_zero,zero_mul,add_zero]
        exact ⟨row0 (by linarith), col2 le_rfl⟩
      all_goals try unfold q
      all_goals push_cast; ring
  have mid : m.Ready (-u) (((k : ℝ)+1)) 0 := by
    apply base.go (t := k) (g := k * plus 0)
    apply leg k 0 0 (-(m.p : ℝ)) 1 0 (plus 0) m.dv0 row0_data.1 row0_data.2 rfl
    · intro l hl
      have he : (l : ℝ) + 1 ≤ k := by exact_mod_cast hl
      rw [mul_zero,add_zero]
      exact ⟨row0 (by nlinarith [mul_le_mul_of_nonneg_right he m.pp.le]),
        col0 (by linarith [Nat.cast_nonneg (α := ℝ) l])⟩
    all_goals ring
  apply mid.go (t := ((k : ℝ)+1)) (g := ((k : ℝ)+1) * plus 0)
  apply leg (k+1) 1 0 (-(m.p : ℝ)) (-1) 0 (plus 0) m.dv0 row1_data.1 row1_data.2 rfl
  · intro l hl
    have he : (l : ℝ) < k + 1 := by exact_mod_cast hl
    rw [mul_zero,add_zero]
    exact ⟨row1 (by nlinarith [m.pp]), col0 (by linarith)⟩
  all_goals push_cast; ring

/-- The predecessor has smaller magnitude unless the target is a multiple
of the step size below the full denominator. In that case reverse sign. -/
lemma descent (P Q : ℕ → Prop) (s q : ℕ) (hs : 0 < s) (hq : 0 < q)
    (base : ∀ n ≤ s, P n)
    (step : ∀ k u : ℕ, u < s →
      (Q ((k+1)*s-u) ∨ (q ≤ (k+1)*s-u ∧ Q ((k+1)*s-u-q))) → P ((k+1)*s+u))
    (n : ℕ) (ih : ∀ j < n, Q j) :
    P n ∨ (2*s ≤ n ∧ n < q ∧ (Q n → P n)) := by
  by_cases h : n ≤ s
  · exact Or.inl (base n h)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero
    (show n / s ≠ 0 from (Nat.div_pos (by omega) hs).ne')
  have hu := Nat.mod_lt n hs
  have e : (k+1)*s + n%s = n := by
    rw [← Nat.succ_eq_add_one, ← hk, Nat.mul_comm, Nat.div_add_mod]
  by_cases he : n%s = 0
  · rw [he,add_zero] at e
    have hgo : Q n ∨ (q ≤ n ∧ Q (n-q)) → P n := by
      intro hh
      have st := step k 0 hs
      rw [Nat.sub_zero, Nat.add_zero, e] at st
      exact st hh
    by_cases hqn : q ≤ n
    · exact Or.inl (hgo (Or.inr ⟨hqn,ih _ (by omega)⟩))
    · have hk' : 2 ≤ k+1 := by
        by_contra! hlt
        have : k = 0 := by omega
        subst k; simp at e; omega
      exact Or.inr ⟨e ▸ Nat.mul_le_mul_right s hk', by omega, fun a ↦ hgo (Or.inl a)⟩
  · exact Or.inl (e ▸ step k _ hu (Or.inl (ih _ (by omega))))

lemma all_peaks (n : ℕ) : m.Peak n ∧ m.Peak (-(n : ℝ)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hp := descent (fun i ↦ m.Peak i) (fun i ↦ m.Peak (-(i : ℝ))) m.r (m.p + m.r)
      m.hr (by have := m.hr; omega)
      (fun i hi ↦ m.small (by linarith [m.pp,Nat.cast_nonneg (α := ℝ) i]) (by exact_mod_cast hi))
      (by
        intro k u hu h
        have le : u ≤ (k+1)*m.r :=
          hu.le.trans (Nat.le_mul_of_pos_left _ (by omega))
        push_cast
        apply m.swing_pos k u (by positivity) (by exact_mod_cast hu)
        rcases h with h|⟨h₁,h₂⟩
        · left; rw [Nat.cast_sub le] at h; push_cast at h; exact h
        · right
          rw [Nat.cast_sub h₁, Nat.cast_sub le] at h₂
          push_cast at h₂
          exact ⟨by unfold q; rw [le_sub_iff_add_le]; exact_mod_cast
            (show m.p+m.r+u ≤ (k+1)*m.r by omega), h₂⟩)
      n (fun j h ↦ (ih j h).2)
    have hn := descent (fun i ↦ m.Peak (-(i : ℝ))) (fun i ↦ m.Peak i) m.p (m.p + m.r)
      m.hp (by have := m.hr; omega)
      (fun i hi ↦ m.small (neg_le_neg (by exact_mod_cast hi))
        (by linarith [m.rp,Nat.cast_nonneg (α := ℝ) i]))
      (by
        intro k u hu h
        have le : u ≤ (k+1)*m.p :=
          hu.le.trans (Nat.le_mul_of_pos_left _ (by omega))
        push_cast
        apply m.swing_neg k u (by positivity) (by exact_mod_cast hu)
        rcases h with h|⟨h₁,h₂⟩
        · left; rw [Nat.cast_sub le] at h; push_cast at h; exact h
        · right
          rw [Nat.cast_sub h₁, Nat.cast_sub le] at h₂
          push_cast at h₂
          exact ⟨by unfold q; rw [le_sub_iff_add_le]; exact_mod_cast
            (show m.p+m.r+u ≤ (k+1)*m.p by omega), h₂⟩)
      n (fun j h ↦ (ih j h).1)
    rcases hp with h|⟨h1,h2,h3⟩ <;> rcases hn with g|⟨g1,g2,g3⟩
    · exact ⟨h,g⟩
    · exact ⟨h,g3 h⟩
    · exact ⟨h3 g,g⟩
    · omega

lemma first : m.Peak m.rad := by
  simpa [rad] using (m.all_peaks (m.p * m.r)).1

end Board

end FictitiousPlay.FourByFour

end

/- ## Cycles and persistent separation from equilibrium -/

open Filter Set Topology
noncomputable section
namespace FictitiousPlay.FourByFour
set_option maxHeartbeats 1200000

namespace Board
variable (m : Board)

/-- During a period the second column bit must be optimal on both sides
of the single special row. Its contribution to the positive count is y. -/
def Label (h y : ℝ) : Prop := (0 ≤ h ∧ y = 1) ∨ (h ≤ 0 ∧ y = 0)

lemma choose_col {h h' y : ℝ} (h0 : Label h y) (h1 : Label h' y) :
    ∃ j k : Fin 4, b j = 0 ∧ b k = 1 ∧ plus j = y ∧ plus k = y ∧
      (∀ w, 0 ≤ w → OCol w h j) ∧ (∀ w, 0 ≤ w → OCol w h' j) ∧
      (∀ w, w ≤ 0 → OCol w h' k) := by
  rcases h0 with ⟨p,rfl⟩|⟨p,rfl⟩
  · have p' : 0 ≤ h' := by unfold Label at h1; grind
    refine ⟨0,2,?_⟩
    simp (config := {decide := true}) [OCol,b,c,plus,B,C,A,mass,p,p']
    norm_num
  · have p' : h' ≤ 0 := by unfold Label at h1; grind
    refine ⟨1,3,?_⟩
    simp (config := {decide := true}) [OCol,b,c,plus,B,C,A,mass,p,p']

lemma choose_row {e : ℝ} (he : e = 1 ∨ e = -1) :
    ∃ i : Fin 4, s i = -1 ∧ d i = e := by
  rcases he with rfl|rfl
  · exact ⟨2, by simp (config := {decide := true}) [s,d,S,D,mass]⟩
  · exact ⟨3, by simp (config := {decide := true}) [s,d,S,D,mass]⟩

lemma period (h e y : ℝ) (he : e = 1 ∨ e = -1) (h0 : Label h y) (h1 : Label (h+e) y) :
    m.Route m.rad 0 h m.rad 0 (h+e) m.len (m.len*y) := by
  obtain ⟨j,k,bj,bk,yj,yk,c0,c1,c2⟩ := choose_col h0 h1
  obtain ⟨i,si,di⟩ := choose_row he
  have jv : m.q * b j - m.p = -(m.p : ℝ) := by rw [bj]; ring
  have kv : m.q * b k - m.p = m.r := by rw [bk]; unfold q; ring
  have hcast : ((m.r-1 : ℕ) : ℝ) = m.r - 1 := by
    rw [Nat.cast_sub m.hr, Nat.cast_one]
  have seg1 : m.Route m.rad 0 h 0 m.r h m.r (m.r*y) := by
    apply leg m.r 0 j (-(m.p : ℝ)) 1 0 y jv row0_data.1 row0_data.2 yj
    · intro l hl
      have hle : (l : ℝ) < m.r := by exact_mod_cast hl
      rw [mul_zero,add_zero]
      exact ⟨row0 (by unfold rad; nlinarith [m.pp]), c0 _ (by positivity)⟩
    all_goals simp [rad]
    all_goals ring
  have seg2 : m.Route 0 m.r h (-(m.p : ℝ)) (m.r-1) (h+e) 1 y := by
    apply leg 1 i j (-(m.p : ℝ)) (-1) e y jv si di yj
    · intro l hl
      rw [show l = 0 by omega, Nat.cast_zero,zero_mul,zero_mul,zero_mul,add_zero,add_zero,
        add_zero]
      exact ⟨⟨Or.inl le_rfl,Or.inl le_rfl⟩, c0 _ m.rp.le⟩
    all_goals push_cast; ring
  have seg3 : m.Route (-(m.p : ℝ)) (m.r-1) (h+e) (-m.rad) 0 (h+e)
      (m.r-1) ((m.r-1)*y) := by
    apply leg (m.r-1) 1 j (-(m.p : ℝ)) (-1) 0 y jv row1_data.1 row1_data.2 yj
    · intro l hl
      have hle : (l : ℝ) < m.r-1 := hcast ▸ (Nat.cast_lt.mpr hl : (l : ℝ) < (↑(m.r-1) : ℝ))
      rw [mul_zero,add_zero]
      exact ⟨row1 (by nlinarith [m.pp]), c1 _ (by linarith)⟩
    all_goals rw [hcast]
    all_goals simp [rad]
    all_goals ring
  have seg4 : m.Route (-m.rad) 0 (h+e) 0 (-(m.p : ℝ)) (h+e) m.p (m.p*y) := by
    apply leg m.p 1 k m.r (-1) 0 y kv row1_data.1 row1_data.2 yk
    · intro l hl
      have hle : (l : ℝ) < m.p := by exact_mod_cast hl
      rw [mul_zero,add_zero]
      exact ⟨row1 (by unfold rad; nlinarith [m.rp]), c2 _ (by simp)⟩
    all_goals simp [rad]
  have seg5 : m.Route 0 (-(m.p : ℝ)) (h+e) m.rad 0 (h+e) m.p (m.p*y) := by
    apply leg m.p 0 k m.r 1 0 y kv row0_data.1 row0_data.2 yk
    · intro l hl
      have hle : (l : ℝ) < m.p := by exact_mod_cast hl
      rw [mul_zero,add_zero]
      exact ⟨row0 (by positivity), c2 _ (by linarith)⟩
    all_goals simp [rad]
  exact (((seg1.join seg2 rfl rfl).join seg3 rfl rfl).join seg4 rfl rfl).join seg5
    (by unfold len q; ring) (by unfold len q; ring)

lemma periods (n : ℕ) (h e y : ℝ) (he : e = 1 ∨ e = -1)
    (ok : ∀ i : ℕ, i ≤ n → Label (h+i*e) y) :
    m.Route m.rad 0 h m.rad 0 (h+n*e) (n*m.len) (n*m.len*y) := by
  induction n with
  | zero => simpa using m.still m.rad 0 h
  | succ n ih =>
    have eq : h + ((n+1 : ℕ) : ℝ) * e = (h+n*e)+e := by push_cast; ring
    have end_ok := ok (n+1) le_rfl
    rw [eq] at end_ok ⊢
    exact (ih fun i hi ↦ ok i (by omega)).join
      (m.period _ _ _ he (ok n (by omega)) end_ok) (by push_cast; ring) (by push_cast; ring)

lemma out_and_back (n : ℕ) :
    m.Route m.rad 0 0 m.rad 0 (-(n : ℝ)) (3*n*m.len) (2*n*m.len) ∧
    m.Route m.rad 0 (-(n : ℝ)) m.rad 0 0 (n*m.len) 0 := by
  have r1 : m.Route m.rad 0 0 m.rad 0 n (n*m.len) (n*m.len) := by
    simpa using m.periods n 0 1 1 (Or.inl rfl)
      (fun i _ ↦ Or.inl ⟨by positivity,rfl⟩)
  have r2 : m.Route m.rad 0 n m.rad 0 0 (n*m.len) (n*m.len) := by
    simpa using m.periods n n (-1) 1 (Or.inr rfl)
      (fun i hi ↦ Or.inl ⟨by linarith [show (i : ℝ) ≤ n by exact_mod_cast hi],rfl⟩)
  have r3 : m.Route m.rad 0 0 m.rad 0 (-(n : ℝ)) (n*m.len) 0 := by
    simpa using m.periods n 0 (-1) 0 (Or.inr rfl)
      (fun i _ ↦ Or.inr ⟨by simp,rfl⟩)
  refine ⟨(r1.join r2 rfl rfl).join r3 (by ring) (by ring), ?_⟩
  simpa using m.periods n (-(n : ℝ)) 1 0 (Or.inl rfl)
    (fun i hi ↦ Or.inr ⟨by linarith [show (i : ℝ) ≤ n by exact_mod_cast hi],rfl⟩)

lemma long : 1 ≤ m.len := by
  have h : (1 : ℝ) ≤ m.p := by exact_mod_cast m.hp
  unfold len q
  linarith [m.rp]

def margin := 1 / (1 + 3*m.len)
lemma margin_pos : 0 < m.margin := one_div_pos.mpr (by linarith [m.long])

theorem diverges : ¬ UniversallyConvergent (game m.a) := by
  apply excursions m.margin_pos (fun z ↦ m.At z m.rad 0 0) _ m.first
  · intro z hz
    obtain ⟨n,hn⟩ := exists_nat_gt (T z)
    obtain ⟨out,back⟩ := m.out_and_back n
    obtain ⟨b,hb,ab,bt,by'⟩ := out z hz
    obtain ⟨t,ht,at',_⟩ := back b ab
    refine ⟨b,t,hb,?_,ht,at'⟩
    have bound : T b * m.margin ≤ n := by
      rw [margin, ← mul_div_assoc, div_le_iff₀ (by linarith [m.long])]
      linarith
    constructor
    · rw [← mul_le_mul_iff_right₀ (tp b), ← H, ab.2.2, mul_neg, neg_le_neg_iff]
      exact bound
    · rw [← mul_le_mul_iff_right₀ (tp b), ← Y, by']
      have yn : 0 ≤ Y z :=
        mul_nonneg (tp z).le (add_nonneg ((z.2 1).property.1 0) ((z.2 1).property.1 2))
      nlinarith [m.long]
  · intro z hz hbad
    have hd := hbad.1.trans_lt (neg_lt_zero.mpr m.margin_pos)
    exact (mul_neg_of_pos_of_neg (tp z) hd).ne hz.2.2

end Board

theorem rational_diverges {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hr : ¬ Irrational α) :
    ¬ UniversallyConvergent (game α) := by
  obtain ⟨q,rfl⟩ := exists_rat_of_not_irrational hr
  have hn : 0 < q.num := Rat.num_pos.mpr (by exact_mod_cast hα.1)
  have hd : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hlt := hα.2
  rw [Rat.cast_def, div_lt_iff₀ hd, one_mul] at hlt
  have hlt' : q.num < (q.den : ℤ) := by exact_mod_cast hlt
  let m : Board := ⟨q.num.toNat, q.den - q.num.toNat, by omega, by omega⟩
  have he : m.a = (q : ℝ) := by
    rw [Rat.cast_def, Board.a, Board.q]
    have h : m.p + m.r = q.den := by change q.num.toNat + (q.den - q.num.toNat) = _; omega
    rw [← Nat.cast_add, h, show (m.p : ℝ) = (q.num : ℝ) by
      change (q.num.toNat : ℝ) = (q.num : ℝ); exact_mod_cast Int.toNat_of_nonneg hn.le]
  rw [← he]
  exact m.diverges

/-- On this affine family, universal convergence distinguishes the irrationals. -/
theorem slice_classification : SliceClassification := by
  intro α hα
  exact ⟨fun h ↦ by_contra fun hn ↦ rational_diverges hα hn h, irrational_converges hα⟩

/-- Even for four actions per player the payoff class is not a countable union of closed sets. -/
theorem not_fsigma : ¬ IsGδ {u : Payoff shape | ¬ UniversallyConvergent u} :=
  not_fsigma_of_slice slice_classification

theorem four_by_four_not_semialgebraic :
    ¬ IsSemialgebraic {u : Payoff shape | UniversallyConvergent u} :=
  fun h ↦ not_fsigma (isGδ_compl_of_semialgebraic h)

/-- The negation of the statement of `classification.variants.semialgebraic`. -/
theorem refutation :
    ¬ ∀ (n : ℕ+) (m : Fin n → ℕ+),
      IsSemialgebraic {u : Payoff m | UniversallyConvergent u} :=
  not_semialgebraic_of_slice slice_classification

end FictitiousPlay.FourByFour

end

/- ## Axiom audit -/

#print axioms FictitiousPlay.FourByFour.irrational_converges
#print axioms FictitiousPlay.FourByFour.rational_diverges
#print axioms FictitiousPlay.FourByFour.slice_classification
#print axioms FictitiousPlay.FourByFour.not_fsigma
#print axioms FictitiousPlay.FourByFour.four_by_four_not_semialgebraic
#print axioms FictitiousPlay.FourByFour.refutation
