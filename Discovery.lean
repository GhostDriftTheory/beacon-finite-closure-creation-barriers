import CreationBarriers.Paths
import Mathlib.Tactic

/-!
# Information, changing requirements, and repair

This file models a fixed, explicitly specified family of possible tasks.  It does
not claim to model every way a human or an AI may discover a research question.
All cost statements concern the supplied nonnegative coordinate weights.
-/

namespace CreationBarriers
namespace Discovery

universe u v w z

section Information

variable {A : Type u} {W : Type v} {E : Type w} {F : Type z}

/-- A valid information cell must be inhabited.  An inconsistent observation is
not admitted as a vacuous guarantee. -/
def CellGood (good : W → A → Prop) (observation : W → E) (e : E) (y : A) : Prop :=
  (∃ w, observation w = e) ∧ ∀ w, observation w = e → good w y

theorem uniformRepair_iff_cellwise_commonDesign
    (good : W → A → Prop) (observation : W → E) (e : E) :
    (∃ y, CellGood good observation e y) ↔
      (∃ w, observation w = e) ∧ ∃ y, ∀ w, observation w = e → good w y := by
  constructor
  · rintro ⟨y, he, hy⟩
    exact ⟨he, y, hy⟩
  · rintro ⟨he, y, hy⟩
    exact ⟨y, he, hy⟩

theorem empty_cell_rejected (good : W → A → Prop) (observation : W → E)
    (e : E) (hempty : ¬ ∃ w, observation w = e) (y : A) :
    ¬ CellGood good observation e y := by
  intro h
  exact hempty h.1

/-- Refinement preserves a guarantee in each inhabited finer cell.  Acquisition
costs are not part of this monotonicity claim. -/
theorem refinement_monotone (good : W → A → Prop)
    (coarse : W → E) (fine : W → F) (f : F → E)
    (hfactor : ∀ w, coarse w = f (fine w)) (e : F)
    (hne : ∃ w, fine w = e) (y : A) :
    CellGood good coarse (f e) y → CellGood good fine e y := by
  rintro ⟨_, hy⟩
  refine ⟨hne, ?_⟩
  intro w hw
  apply hy w
  rw [hfactor w, hw]

theorem shared_design_is_cell_good
    (good : W → A → Prop) (observation : W → E) (e : E)
    (hne : ∃ w, observation w = e) (y : A) (hy : ∀ w, good w y) :
    CellGood good observation e y := ⟨hne, fun w _ => hy w⟩

end Information

section InformationRepair

variable {V : Type u} [Fintype V] [DecidableEq V] {X : V → Type v}
variable {W : Type w} {E : Type z}

omit [DecidableEq V] in
/-- A genuine zero-penalty boundary: if the old design already works in every
compatible world, no coordinate change is required even before identifying it. -/
theorem shared_accepted_old_zero_repair
    (a : ∀ v, X v) (good : W → (∀ v, X v) → Prop)
    (observation : W → E) (e : E) (hne : ∃ w, observation w = e)
    (ha : ∀ w, good w a) (weights : V → ℕ) (P : Finset V) :
    ∃ y, CellGood good observation e y ∧ Diff a y ⊆ P ∧ Cost weights a y = 0 := by
  exact accepted_old_has_zero_repair a (CellGood good observation e)
    (shared_design_is_cell_good good observation e hne a ha) weights P

/-- The general weighted hitting-set theorem is used with the robust cell
predicate; information is therefore coupled to repair, not merely juxtaposed. -/
theorem cell_budgetRepair_iff_weightedHittingSet
    (a : ∀ v, X v) (good : W → (∀ v, X v) → Prop)
    (observation : W → E) (e : E) (weights : V → ℕ)
    (P : Finset V) (B : ℕ) :
    (∃ y, CellGood good observation e y ∧ Diff a y ⊆ P ∧ Cost weights a y ≤ B) ↔
    (∃ H, H ⊆ P ∧ HitsAll a (CellGood good observation e) H ∧ Weight weights H ≤ B) := by
  exact budgetRepair_iff_weightedHittingSet a (CellGood good observation e) weights P B

omit [DecidableEq V] in
theorem refinement_preserves_budgetRepair
    {F : Type*} (a : ∀ v, X v) (good : W → (∀ v, X v) → Prop)
    (coarse : W → E) (fine : W → F) (f : F → E)
    (hfactor : ∀ w, coarse w = f (fine w)) (e : F)
    (hne : ∃ w, fine w = e) (weights : V → ℕ) (P : Finset V) (B : ℕ) :
    (∃ y, CellGood good coarse (f e) y ∧ Diff a y ⊆ P ∧ Cost weights a y ≤ B) →
    ∃ y, CellGood good fine e y ∧ Diff a y ⊆ P ∧ Cost weights a y ≤ B := by
  rintro ⟨y, hy, hp, hb⟩
  exact ⟨y, refinement_monotone good coarse fine f hfactor e hne y hy, hp, hb⟩

end InformationRepair

section GapFamily

variable {n : ℕ}

def allFalse (n : ℕ) : Fin n → Bool := fun _ => false
def allTrue (n : ℕ) : Fin n → Bool := fun _ => true
def oneHot (i : Fin n) : Fin n → Bool := fun v => decide (v = i)

def WorldGood (i : Fin n) (y : Fin n → Bool) : Prop :=
  y = oneHot i ∨ y = allTrue n

def RobustGood (n : ℕ) (y : Fin n → Bool) : Prop := ∀ i : Fin n, WorldGood i y

@[simp] theorem oneHot_self (i : Fin n) : oneHot i i = true := by simp [oneHot]

theorem oneHot_injective : Function.Injective (@oneHot n) := by
  intro i j h
  have hv := congrFun h i
  simpa [oneHot] using hv

theorem two_distinct_indices (hn : 2 ≤ n) : ∃ i j : Fin n, i ≠ j := by
  refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_⟩
  intro h
  have hv := congrArg Fin.val h
  simp at hv

theorem robust_iff_allTrue (hn : 2 ≤ n) (y : Fin n → Bool) :
    RobustGood n y ↔ y = allTrue n := by
  constructor
  · intro hy
    obtain ⟨i, j, hij⟩ := two_distinct_indices hn
    rcases hy i with hi | h
    · rcases hy j with hj | h
      · exact False.elim (hij (oneHot_injective (hi.symm.trans hj)))
      · exact h
    · exact h
  · rintro rfl i
    exact Or.inr rfl

theorem constant_observation_iff_robust (hn : 2 ≤ n) (y : Fin n → Bool) :
    CellGood (@WorldGood n) (fun _ => ()) () y ↔ RobustGood n y := by
  constructor
  · rintro ⟨_, h⟩ i
    exact h i rfl
  · intro h
    exact ⟨⟨⟨0, by omega⟩, rfl⟩, fun i _ => h i⟩

theorem identity_observation_iff_worldGood (i : Fin n) (y : Fin n → Bool) :
    CellGood (@WorldGood n) id i y ↔ WorldGood i y := by
  constructor
  · exact fun h => h.2 i rfl
  · intro h
    refine ⟨⟨i, rfl⟩, ?_⟩
    intro j hj
    change j = i at hj
    subst j
    exact h

@[simp] theorem diff_oneHot (i : Fin n) : Diff (allFalse n) (oneHot i) = {i} := by
  classical
  ext v
  simp [Diff, allFalse, oneHot]

@[simp] theorem diff_allTrue : Diff (allFalse n) (allTrue n) = Finset.univ := by
  classical
  ext v
  simp [Diff, allFalse, allTrue]

@[simp] theorem cost_oneHot (i : Fin n) : Cost (fun _ => 1) (allFalse n) (oneHot i) = 1 := by
  classical
  simp [Cost, Weight]

@[simp] theorem cost_allTrue : Cost (fun _ => 1) (allFalse n) (allTrue n) = n := by
  classical
  simp [Cost, Weight]

/-- The minimum is characterized by both an attaining witness and a lower bound. -/
theorem known_minimum_one (i : Fin n) :
    (WorldGood i (oneHot i) ∧ Cost (fun _ => 1) (allFalse n) (oneHot i) = 1) ∧
    (∀ y, WorldGood i y → 1 ≤ Cost (fun _ => 1) (allFalse n) y) := by
  refine ⟨⟨Or.inl rfl, cost_oneHot i⟩, ?_⟩
  intro y hy
  rcases hy with rfl | rfl
  · simp
  · simp only [cost_allTrue]
    have hi := i.isLt
    omega

theorem identified_task_budgetRepair (i : Fin n) (P : Finset (Fin n))
    (B : ℕ) (hip : i ∈ P) (hB : 1 ≤ B) :
    ∃ y, CellGood (@WorldGood n) id i y ∧ Diff (allFalse n) y ⊆ P ∧
      Cost (fun _ => 1) (allFalse n) y ≤ B := by
  refine ⟨oneHot i, (identity_observation_iff_worldGood i _).mpr (Or.inl rfl), ?_, ?_⟩
  · simpa using (Finset.singleton_subset_iff.mpr hip)
  · simpa using hB

theorem known_budgetRepair_iff (i : Fin n) (P : Finset (Fin n)) (B : ℕ) :
    (∃ y, WorldGood i y ∧ Diff (allFalse n) y ⊆ P ∧
      Cost (fun _ => 1) (allFalse n) y ≤ B) ↔ i ∈ P ∧ 1 ≤ B := by
  constructor
  · rintro ⟨y, hy, hp, hb⟩
    have hi : y i = true := by
      rcases hy with rfl | rfl
      · exact oneHot_self i
      · rfl
    refine ⟨hp ?_, ((known_minimum_one i).2 y hy).trans hb⟩
    apply (mem_Diff (allFalse n) y i).mpr
    simp [hi, allFalse]
  · rintro ⟨hi, hb⟩
    exact ⟨oneHot i, Or.inl rfl,
      by simpa using (Finset.singleton_subset_iff.mpr hi), by simpa using hb⟩

theorem robust_minimum_n (hn : 2 ≤ n) :
    (RobustGood n (allTrue n) ∧ Cost (fun _ => 1) (allFalse n) (allTrue n) = n) ∧
    (∀ y, RobustGood n y → Cost (fun _ => 1) (allFalse n) y = n) := by
  refine ⟨⟨fun _ => Or.inr rfl, cost_allTrue⟩, ?_⟩
  intro y hy
  rw [(robust_iff_allTrue hn y).mp hy]
  exact cost_allTrue

theorem robust_extendable_iff (hn : 2 ≤ n) (U : Finset (Fin n)) :
    Extendable (allFalse n) (RobustGood n) U ↔ U = ∅ := by
  constructor
  · rintro ⟨y, hy, hkeep⟩
    have heq := (robust_iff_allTrue hn y).mp hy
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro v hv
    have h := hkeep v hv
    rw [heq] at h
    simp [allFalse, allTrue] at h
  · rintro rfl
    exact ⟨allTrue n, fun _ => Or.inr rfl, by simp⟩

theorem robust_blocked_iff (hn : 2 ≤ n) (U : Finset (Fin n)) :
    Blocked (allFalse n) (RobustGood n) U ↔ U.Nonempty := by
  rw [Blocked, robust_extendable_iff hn]
  exact Finset.nonempty_iff_ne_empty.symm

theorem minimal_obstructions_singletons (hn : 2 ≤ n) (U : Finset (Fin n)) :
    MinBlocked (allFalse n) (RobustGood n) U ↔ ∃ i, U = {i} := by
  constructor
  · rintro ⟨hblock, hmin⟩
    obtain ⟨i, hi⟩ := (robust_blocked_iff hn U).mp hblock
    refine ⟨i, ?_⟩
    by_contra hne
    have hsub : ({i} : Finset (Fin n)) ⊂ U :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hi, Ne.symm hne⟩
    exact hmin {i} hsub ((robust_blocked_iff hn {i}).mpr (by simp))
  · rintro ⟨i, rfl⟩
    refine ⟨(robust_blocked_iff hn {i}).mpr (by simp), ?_⟩
    intro U hU
    have hempty : U = ∅ := Finset.ssubset_singleton_iff.mp hU
    rw [hempty, Blocked, robust_extendable_iff hn]
    simp

theorem robust_budgetRepair_iff (hn : 2 ≤ n) (P : Finset (Fin n)) (B : ℕ) :
    (∃ y, RobustGood n y ∧ Diff (allFalse n) y ⊆ P ∧
      Cost (fun _ => 1) (allFalse n) y ≤ B) ↔
      P = Finset.univ ∧ n ≤ B := by
  constructor
  · rintro ⟨y, hy, hp, hb⟩
    have heq := (robust_iff_allTrue hn y).mp hy
    subst y
    simp only [diff_allTrue, Finset.univ_subset_iff, cost_allTrue] at hp hb
    exact ⟨hp, hb⟩
  · rintro ⟨rfl, hb⟩
    exact ⟨allTrue n, fun _ => Or.inr rfl, Finset.subset_univ _, by simpa using hb⟩

/-- This specializes the general obstruction duality to the arbitrary-size
uncertainty family.  The value n is not a measured R&D cost multiplier. -/
theorem uncertainty_hittingSet_iff (hn : 2 ≤ n) (P : Finset (Fin n)) (B : ℕ) :
    (∃ H, H ⊆ P ∧ HitsAll (allFalse n) (RobustGood n) H ∧
      Weight (fun _ => 1) H ≤ B) ↔ P = Finset.univ ∧ n ≤ B := by
  rw [← budgetRepair_iff_weightedHittingSet (allFalse n) (RobustGood n) (fun _ => 1) P B]
  exact robust_budgetRepair_iff hn P B

theorem uncertainty_rework_gap_arbitrary_n (hn : 2 ≤ n) (B : ℕ)
    (hB : 1 ≤ B) (hBn : B < n) :
    (∀ i : Fin n, ∃ y, WorldGood i y ∧ Cost (fun _ => 1) (allFalse n) y ≤ B) ∧
    ¬ (∃ y, RobustGood n y ∧ Cost (fun _ => 1) (allFalse n) y ≤ B) := by
  refine ⟨?_, ?_⟩
  · intro i
    exact ⟨oneHot i, Or.inl rfl, by simpa using hB⟩
  · rintro ⟨y, hy, hb⟩
    rw [(robust_minimum_n hn).2 y hy] at hb
    omega

theorem frozen_coordinate_blocks_robust_repair (hn : 2 ≤ n) (i : Fin n) :
    ¬ Extendable (allFalse n) (RobustGood n) {i} := by
  rw [robust_extendable_iff hn]
  simp

theorem individual_feasible_no_uniform_design (hn : 2 ≤ n) :
    (∀ i : Fin n, ∃ y : Fin n → Bool, y = oneHot i) ∧
    ¬ (∃ y : Fin n → Bool, ∀ i, y = oneHot i) := by
  refine ⟨fun i => ⟨oneHot i, rfl⟩, ?_⟩
  rintro ⟨y, hy⟩
  obtain ⟨i, j, hij⟩ := two_distinct_indices hn
  exact hij (oneHot_injective ((hy i).symm.trans (hy j)))

/-- The special direct-repair path model has no further intermediate restrictions.
This is not asserted to describe every real research organization's paths. -/
def DirectTaskReachable (good : (Fin n → Bool) → Prop)
    (P : Finset (Fin n)) (B : ℕ) : Prop :=
  ∃ y spent, CostedPath (fun x y => Diff x y ⊆ P) (Cost (fun _ => 1))
    (allFalse n) y spent ∧ good y ∧ spent ≤ B

theorem known_direct_budget_iff (i : Fin n) (P : Finset (Fin n)) (B : ℕ) :
    DirectTaskReachable (WorldGood i) P B ↔ i ∈ P ∧ 1 ≤ B := by
  unfold DirectTaskReachable
  exact (directRepair_complete_iff (allFalse n) (WorldGood i) (fun _ => 1) P B).trans
    ((budgetRepair_iff_weightedHittingSet (allFalse n) (WorldGood i)
      (fun _ => 1) P B).symm.trans (known_budgetRepair_iff i P B))

/-- E3: the same coordinate types, costs and task family are used on both sides.
This actually composes C2, weighted obstruction duality and the path theorem. -/
theorem integrated_gap_family (hn : 2 ≤ n) (P : Finset (Fin n)) (B : ℕ) :
    (DirectTaskReachable (RobustGood n) P B ↔ P = Finset.univ ∧ n ≤ B) ∧
    (∀ i : Fin n, i ∈ P → 1 ≤ B → DirectTaskReachable (WorldGood i) P B) := by
  constructor
  · unfold DirectTaskReachable
    exact (directRepair_complete_iff (allFalse n) (RobustGood n)
      (fun _ => 1) P B).trans (uncertainty_hittingSet_iff hn P B)
  · intro i hi hB
    apply (directRepair_complete_iff (allFalse n) (WorldGood i) (fun _ => 1) P B).mpr
    apply (budgetRepair_iff_weightedHittingSet (allFalse n) (WorldGood i)
      (fun _ => 1) P B).mp
    exact ⟨oneHot i, Or.inl rfl,
      by simpa using (Finset.singleton_subset_iff.mpr hi), by simpa using hB⟩

theorem integrated_budget_gap (hn : 2 ≤ n) (B : ℕ) (hB : 1 ≤ B) (hBn : B < n) :
    (∀ i : Fin n, DirectTaskReachable (WorldGood i) Finset.univ B) ∧
    ¬ DirectTaskReachable (RobustGood n) Finset.univ B := by
  have hg := integrated_gap_family hn Finset.univ B
  refine ⟨fun i => hg.2 i (Finset.mem_univ i) hB, ?_⟩
  intro h
  have hb := (hg.1.mp h).2
  omega

theorem integrated_frozen_coordinate (hn : 2 ≤ n) (P : Finset (Fin n)) (B : ℕ)
    (i : Fin n) (hi : i ∉ P) : ¬ DirectTaskReachable (RobustGood n) P B := by
  intro h
  have hp := ((integrated_gap_family hn P B).1.mp h).1
  apply hi
  rw [hp]
  exact Finset.mem_univ i

end GapFamily

section EqualityChain

/-- Consecutive coordinates must agree; the first is newly required to be true. -/
def ChainGood (n : ℕ) (y : Fin (n + 1) → Bool) : Prop :=
  y 0 = true ∧ ∀ (i j : Fin (n + 1)), i.val + 1 = j.val → y i = y j

theorem chain_iff_allTrue (n : ℕ) (y : Fin (n + 1) → Bool) :
    ChainGood n y ↔ y = allTrue (n + 1) := by
  constructor
  · rintro ⟨hzero, hstep⟩
    have hval : ∀ k (hk : k < n + 1), y ⟨k, hk⟩ = true := by
      intro k
      induction k with
      | zero => intro hk; exact hzero
      | succ k ih =>
        intro hk
        have hprev : k < n + 1 := by omega
        exact (hstep ⟨k, hprev⟩ ⟨k + 1, hk⟩ rfl).symm.trans (ih hprev)
    funext i
    exact hval i.val i.isLt
  · rintro rfl
    simp [ChainGood, allTrue]

theorem connected_equalities_force_rework (n : ℕ) (y : Fin (n + 1) → Bool)
    (hy : ChainGood n y) :
    Diff (allFalse (n + 1)) y = Finset.univ ∧
    Cost (fun _ => 1) (allFalse (n + 1)) y = n + 1 := by
  rw [(chain_iff_allTrue n y).mp hy]
  exact ⟨diff_allTrue, cost_allTrue⟩

theorem chain_cost_attained (n : ℕ) :
    ChainGood n (allTrue (n + 1)) ∧
    Cost (fun _ => 1) (allFalse (n + 1)) (allTrue (n + 1)) = n + 1 := by
  exact ⟨(chain_iff_allTrue n _).mpr rfl, cost_allTrue⟩

theorem chain_frozen_coordinate_impossible (n : ℕ) (i : Fin (n + 1)) :
    ¬ Extendable (allFalse (n + 1)) (ChainGood n) {i} := by
  rintro ⟨y, hy, hkeep⟩
  have h := hkeep i (by simp)
  rw [(chain_iff_allTrue n y).mp hy] at h
  simp [allFalse, allTrue] at h

/-- With no cross-coordinate equalities, the same true-at-i update has a one-edit
solution, while every other coordinate (the preserved core) stays unchanged. -/
theorem independent_adapter_one_edit {n : ℕ} (i : Fin n) :
    oneHot i i = true ∧
    (∀ v, v ≠ i → oneHot i v = allFalse n v) ∧
    Cost (fun _ => 1) (allFalse n) (oneHot i) = 1 := by
  refine ⟨oneHot_self i, ?_, cost_oneHot i⟩
  intro v hv
  simp [oneHot, allFalse, hv]

end EqualityChain

end Discovery
end CreationBarriers
