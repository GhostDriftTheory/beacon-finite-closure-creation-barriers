import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Repair under fixed coordinates, permissions, and a budget

The candidate types may be infinite. Only the coordinate type is finite.
Weights are nonnegative abstract units; they are not measured research costs.
The hitting-set duality is classical diagnosis mathematics, not a novelty claim.
-/

namespace CreationBarriers

open Finset
open scoped BigOperators

universe u v
variable {V : Type u} [Fintype V] [DecidableEq V] {X : V → Type v}

/-- A new acceptable design extending the old values on `U`. -/
def Extendable (a : ∀ i, X i) (good : (∀ i, X i) → Prop) (U : Finset V) : Prop :=
  ∃ y, good y ∧ ∀ i ∈ U, y i = a i

def Blocked (a : ∀ i, X i) (good : (∀ i, X i) → Prop) (U : Finset V) : Prop :=
  ¬ Extendable a good U

def MinBlocked (a : ∀ i, X i) (good : (∀ i, X i) → Prop) (U : Finset V) : Prop :=
  Blocked a good U ∧ ∀ W, W ⊂ U → ¬ Blocked a good W

def HitsAll (a : ∀ i, X i) (good : (∀ i, X i) → Prop) (H : Finset V) : Prop :=
  ∀ U, MinBlocked a good U → (U ∩ H).Nonempty

noncomputable def Diff (a y : ∀ i, X i) : Finset V := by
  classical
  exact univ.filter (fun i => y i ≠ a i)

def Weight (w : V → ℕ) (H : Finset V) : ℕ := ∑ i ∈ H, w i

noncomputable def Cost (w : V → ℕ) (a y : ∀ i, X i) : ℕ := Weight w (Diff a y)

omit [DecidableEq V] in
@[simp] theorem mem_Diff (a y : ∀ i, X i) (i : V) : i ∈ Diff a y ↔ y i ≠ a i := by
  classical
  simp [Diff]

omit [DecidableEq V] in
@[simp] theorem Diff_self (a : ∀ i, X i) : Diff a a = ∅ := by
  classical
  ext i
  simp

omit [Fintype V] [DecidableEq V] in
@[simp] theorem Weight_empty (w : V → ℕ) : Weight w ∅ = 0 := by simp [Weight]

omit [DecidableEq V] in
@[simp] theorem Cost_self (w : V → ℕ) (a : ∀ i, X i) : Cost w a a = 0 := by
  simp [Cost]

omit [Fintype V] [DecidableEq V] in
theorem Weight_mono (w : V → ℕ) {H K : Finset V} (h : H ⊆ K) :
    Weight w H ≤ Weight w K := Finset.sum_le_sum_of_subset h

theorem Diff_trans_subset (a b c : ∀ i, X i) : Diff a c ⊆ Diff a b ∪ Diff b c := by
  classical
  intro i hi
  simp only [mem_union, mem_Diff] at *
  by_cases h : b i = a i
  · exact Or.inr (fun hc => hi (hc.trans h))
  · exact Or.inl h

omit [Fintype V] in
theorem Weight_union_le (w : V → ℕ) (H K : Finset V) :
    Weight w (H ∪ K) ≤ Weight w H + Weight w K := by
  classical
  have h := Finset.sum_union_inter (s₁ := H) (s₂ := K) (f := w)
  unfold Weight
  omega

theorem Cost_triangle (w : V → ℕ) (a b c : ∀ i, X i) :
    Cost w a c ≤ Cost w a b + Cost w b c :=
  (Weight_mono w (Diff_trans_subset a b c)).trans (Weight_union_le w _ _)

omit [DecidableEq V] in
theorem Diff_subset_iff (a y : ∀ i, X i) (P : Finset V) :
    Diff a y ⊆ P ↔ ∀ i, i ∉ P → y i = a i := by
  classical
  constructor
  · intro h i hi
    by_contra hn
    exact hi (h ((mem_Diff a y i).2 hn))
  · intro h i hi
    by_contra hn
    exact (mem_Diff a y i).1 hi (h i hn)

omit [Fintype V] [DecidableEq V] in
theorem Extendable_antitone (a : ∀ i, X i) (good : (∀ i, X i) → Prop)
    {U W : Finset V} (h : U ⊆ W) : Extendable a good W → Extendable a good U := by
  rintro ⟨y, hy, hfix⟩
  exact ⟨y, hy, fun i hi => hfix i (h hi)⟩

theorem exists_minBlocked_subset (a : ∀ i, X i) (good : (∀ i, X i) → Prop)
    (U : Finset V) (h : Blocked a good U) :
    ∃ M, M ⊆ U ∧ MinBlocked a good M := by
  classical
  refine Finset.strongInductionOn
    (p := fun U => Blocked a good U → ∃ M, M ⊆ U ∧ MinBlocked a good M) U ?_ h
  intro W ih hW
  by_cases hm : ∀ Z, Z ⊂ W → ¬ Blocked a good Z
  · exact ⟨W, subset_rfl, hW, hm⟩
  · push_neg at hm
    obtain ⟨Z, hZW, hZ⟩ := hm
    obtain ⟨M, hMZ, hM⟩ := ih Z hZW hZ
    exact ⟨M, hMZ.trans hZW.1, hM⟩

/-- A successful repair must change at least one coordinate of every blocked set. -/
theorem good_hits_blocked (a y : ∀ i, X i) (good : (∀ i, X i) → Prop)
    (hy : good y) (U : Finset V) (hU : Blocked a good U) :
    (U ∩ Diff a y).Nonempty := by
  classical
  by_contra h
  apply hU
  refine ⟨y, hy, ?_⟩
  intro i hi
  by_contra hneq
  exact h ⟨i, mem_inter.2 ⟨hi, (mem_Diff a y i).2 hneq⟩⟩

/-- Permission is sufficient exactly when it hits all minimal frozen obstructions. -/
theorem repair_iff_hits_minimal_obstructions (a : ∀ i, X i)
    (good : (∀ i, X i) → Prop) (P : Finset V) :
    Extendable a good (univ \ P) ↔ HitsAll a good P := by
  classical
  constructor
  · rintro ⟨y, hy, hfix⟩ U hU
    obtain ⟨i, hi⟩ := good_hits_blocked a y good hy U hU.1
    obtain ⟨hiU, hid⟩ := mem_inter.1 hi
    refine ⟨i, mem_inter.2 ⟨hiU, ?_⟩⟩
    by_contra hn
    exact (mem_Diff a y i).1 hid (hfix i (mem_sdiff.2 ⟨mem_univ i, hn⟩))
  · intro h
    by_contra hn
    obtain ⟨U, hU, hm⟩ := exists_minBlocked_subset a good (univ \ P) hn
    obtain ⟨i, hi⟩ := h U hm
    obtain ⟨hiU, hiP⟩ := mem_inter.1 hi
    exact (mem_sdiff.1 (hU hiU)).2 hiP

theorem repair_iff_diff_subset (a : ∀ i, X i) (good : (∀ i, X i) → Prop)
    (P : Finset V) :
    Extendable a good (univ \ P) ↔ ∃ y, good y ∧ Diff a y ⊆ P := by
  classical
  constructor
  · rintro ⟨y, hy, hf⟩
    exact ⟨y, hy, (Diff_subset_iff a y P).2 fun i hi =>
      hf i (mem_sdiff.2 ⟨mem_univ i, hi⟩)⟩
  · rintro ⟨y, hy, hs⟩
    exact ⟨y, hy, fun i hi => (Diff_subset_iff a y P).1 hs i (mem_sdiff.1 hi).2⟩

/-- The main duality, including zero weights and an impossible new specification. -/
theorem budgetRepair_iff_weightedHittingSet (a : ∀ i, X i)
    (good : (∀ i, X i) → Prop) (w : V → ℕ) (P : Finset V) (B : ℕ) :
    (∃ y, good y ∧ Diff a y ⊆ P ∧ Cost w a y ≤ B) ↔
    (∃ H, H ⊆ P ∧ HitsAll a good H ∧ Weight w H ≤ B) := by
  classical
  constructor
  · rintro ⟨y, hy, hp, hc⟩
    refine ⟨Diff a y, hp, ?_, hc⟩
    intro U hU
    exact good_hits_blocked a y good hy U hU.1
  · rintro ⟨H, hHP, hhit, hw⟩
    obtain ⟨y, hy, hs⟩ := (repair_iff_diff_subset a good H).1
      ((repair_iff_hits_minimal_obstructions a good H).2 hhit)
    exact ⟨y, hy, hs.trans hHP, (Weight_mono w hs).trans hw⟩

omit [Fintype V] [DecidableEq V] in
theorem impossible_iff_empty_minBlocked (a : ∀ i, X i) (good : (∀ i, X i) → Prop) :
    (¬ ∃ y, good y) ↔ MinBlocked a good ∅ := by
  classical
  simp [MinBlocked, Blocked, Extendable]

omit [DecidableEq V] in
theorem accepted_old_has_zero_repair (a : ∀ i, X i) (good : (∀ i, X i) → Prop)
    (ha : good a) (w : V → ℕ) (P : Finset V) :
    ∃ y, good y ∧ Diff a y ⊆ P ∧ Cost w a y = 0 := by
  exact ⟨a, ha, by simp, Cost_self w a⟩

theorem frozen_obstruction_blocks_repair (a : ∀ i, X i) (good : (∀ i, X i) → Prop)
    (P U : Finset V) (hU : Blocked a good U) (hUP : U ⊆ univ \ P) :
    ¬ ∃ y, good y ∧ Diff a y ⊆ P := by
  intro h
  exact hU (Extendable_antitone a good hUP ((repair_iff_diff_subset a good P).2 h))

/-- Pairwise disjoint obstructions permit additive lower bounds without double counting. -/
theorem disjointObstructions_cost_lowerBound {I : Type*} [Fintype I]
    (a y : ∀ i, X i) (good : (∀ i, X i) → Prop) (hy : good y)
    (U : I → Finset V) (w : V → ℕ) (m : I → ℕ)
    (hb : ∀ i, Blocked a good (U i))
    (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hw : ∀ i v, v ∈ U i → m i ≤ w v) :
    ∑ i, m i ≤ Cost w a y := by
  classical
  have hex : ∀ i, ∃ v, v ∈ U i ∧ v ∈ Diff a y := by
    intro i
    simpa only [Finset.Nonempty, mem_inter] using good_hits_blocked a y good hy (U i) (hb i)
  choose f hfU hfd using hex
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    exact Finset.disjoint_left.1 (hd i j hne) (hfU i) (hij ▸ hfU j)
  calc
    ∑ i, m i ≤ ∑ i, w (f i) := Finset.sum_le_sum fun i _ => hw i (f i) (hfU i)
    _ = ∑ v ∈ univ.image f, w v := (Finset.sum_image (fun i _ j _ h => hinj h)).symm
    _ ≤ Cost w a y := Weight_mono w (by
      intro v hv
      obtain ⟨i, _, rfl⟩ := mem_image.1 hv
      exact hfd i)

omit [Fintype V] [DecidableEq V] in
/-- Reusing a core means extending its fixed values, not preserving a name or wrapper. -/
theorem reuse_core_iff_frozen_core_extendable (a : ∀ i, X i)
    (good : (∀ i, X i) → Prop) (K : Finset V) :
    (∃ y, good y ∧ ∀ i ∈ K, y i = a i) ↔ Extendable a good K := Iff.rfl

/-! Two blocked sets can be repaired by the same coordinate. Their unit lower
bounds must not be added unless disjointness (or another valid packing bound)
has been established. -/

theorem overlappingObstructions_do_not_add :
    let old : Fin 3 → Bool := fun _ => false
    let good : (Fin 3 → Bool) → Prop := fun x => x 1 = true
    let repaired : Fin 3 → Bool := fun i => decide (i = 1)
    Blocked old good ({0, 1} : Finset (Fin 3)) ∧
    Blocked old good ({1, 2} : Finset (Fin 3)) ∧
    good repaired ∧ Cost (fun _ => 1) old repaired = 1 := by
  dsimp
  refine ⟨?_, ?_, by decide, ?_⟩
  · rintro ⟨y, hy, hf⟩
    have h := hf 1 (by simp)
    simp at h
    simp [h] at hy
  · rintro ⟨y, hy, hf⟩
    have h := hf 1 (by simp)
    simp at h
    simp [h] at hy
  · have hd : Diff (fun _ : Fin 3 => false) (fun i => decide (i = 1)) = {1} := by
      ext i
      simp [Diff]
    simp [Cost, hd, Weight]

end CreationBarriers
