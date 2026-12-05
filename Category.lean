import CreationBarriers.Repair
import Mathlib.CategoryTheory.Limits.Types.Shapes
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic

/-!
# Categorical compatibility, refinement, and positive/negative gluing results

A diagram is a genuine `Type`-valued functor. Its limit always exists; lack of a
compatible design means that the limit type has no element, not that the limit
fails to exist. All examples are abstract design models, not empirical estimates.
-/

universe u

namespace CreationBarriers
namespace Categorical

open CategoryTheory CategoryTheory.Limits

/-- Variables and independently specified local constraints are different objects. -/
inductive Node {V C : Type} (scope : C → V → Prop) : Type
  | var : V → Node scope
  | constraint : C → Node scope

variable {V C : Type} (scope : C → V → Prop)

/-- The only nonidentity arrows project a constraint to one of its variables. -/
inductive Arrow : Node scope → Node scope → Type
  | identity (j) : Arrow j j
  | project (c : C) (v : V) (h : scope c v) :
      Arrow (Node.constraint c) (Node.var v)

namespace Arrow

def comp : {i j k : Node scope} → Arrow scope i j → Arrow scope j k → Arrow scope i k
  | _, _, _, .identity _, g => g
  | _, _, _, .project c v h, .identity _ => .project c v h

end Arrow

instance incidenceCategory : Category (Node scope) where
  Hom := Arrow scope
  id := Arrow.identity
  comp := Arrow.comp scope
  id_comp := by intro X Y f; cases f <;> rfl
  comp_id := by intro X Y f; cases f <;> rfl
  assoc := by
    intro W X Y Z f g h
    cases f <;> cases g <;> cases h <;> rfl

/-- A general incidence diagram allows multiple local witnesses over the same tuple. -/
def incidenceDiagram (X : V → Type u) (Y : C → Type u)
    (project : ∀ c v, scope c v → Y c → X v) :
    @Functor (Node scope) (incidenceCategory scope) (Type u) inferInstance where
  obj := fun j => match j with
    | .var v => X v
    | .constraint c => Y c
  map := fun f => match f with
    | .identity _ => id
    | .project c v h => project c v h
  map_id := by intro j; rfl
  map_comp := by intro i j k f g; cases f <;> cases g <;> rfl

variable (X : V → Type u)

abbrev LocalTuple (c : C) := ∀ v : {v // scope c v}, X v.val

def restrict (x : ∀ v, X v) (c : C) : LocalTuple scope X c := fun v => x v.val

variable (R : ∀ c, LocalTuple scope X c → Prop)

def Good (x : ∀ v, X v) : Prop := ∀ c, R c (restrict scope X x c)

abbrev Solutions := {x : ∀ v, X v // Good scope X R x}

/-- The constraint object contains the tuple itself and a proof of its acceptance. -/
def constraintDiagram :
    @Functor (Node scope) (incidenceCategory scope) (Type u) inferInstance :=
  incidenceDiagram scope X (fun c => {t : LocalTuple scope X c // R c t})
    (fun _ v h t => t.val ⟨v, h⟩)

/-- Restricting a compatible section to variable objects loses no constraint data. -/
def sectionsEquivSolutions :
    (constraintDiagram scope X R).sections ≃ Solutions scope X R where
  toFun s := ⟨fun v => s.val (.var v), by
    intro c
    have heq : (s.val (.constraint c)).val =
        restrict scope X (fun v => s.val (.var v)) c := by
      funext v
      exact s.property (Arrow.project c v.val v.property)
    rw [← heq]
    exact (s.val (.constraint c)).property⟩
  invFun x := ⟨(fun j => match j with
    | .var v => x.val v
    | .constraint c => ⟨restrict scope X x.val c, x.property c⟩), by
      intro i j f
      cases f <;> rfl⟩
  left_inv s := by
    apply Subtype.ext
    funext j
    cases j with
    | var v => rfl
    | constraint c =>
      apply Subtype.ext
      funext v
      exact (s.property (Arrow.project c v.val v.property)).symm
  right_inv x := by apply Subtype.ext; rfl

/-- A1: the actual categorical limit is equivalent to the globally accepted designs. -/
noncomputable def compatibleAssignments_equiv_limit :
    limit (constraintDiagram scope X R) ≃ Solutions scope X R :=
  (Types.limitEquivSections _).trans (sectionsEquivSolutions scope X R)

@[simp] theorem compatibleAssignments_variable
    (z : limit (constraintDiagram scope X R)) (v : V) :
    (compatibleAssignments_equiv_limit scope X R z).val v =
      limit.π (constraintDiagram scope X R) (.var v) z := by
  exact Types.limitEquivSections_apply _ z (.var v)

@[simp] theorem compatibleAssignments_inverse_variable
    (x : Solutions scope X R) (v : V) :
    limit.π (constraintDiagram scope X R) (.var v)
      ((compatibleAssignments_equiv_limit scope X R).symm x) = x.val v := by
  exact Types.limitEquivSections_symm_apply (constraintDiagram scope X R)
    ((sectionsEquivSolutions scope X R).symm x) (Node.var v)

theorem compatibleAssignments_nonempty_iff :
    Nonempty (limit (constraintDiagram scope X R)) ↔ ∃ x, Good scope X R x := by
  constructor
  · rintro ⟨z⟩
    exact ⟨(compatibleAssignments_equiv_limit scope X R z).val,
      (compatibleAssignments_equiv_limit scope X R z).property⟩
  · rintro ⟨x, hx⟩
    exact ⟨(compatibleAssignments_equiv_limit scope X R).symm ⟨x, hx⟩⟩

/-- Strengthening the local predicates gives a natural transformation on the same shape. -/
def refinement (Rnew : ∀ c, LocalTuple scope X c → Prop)
    (h : ∀ c t, Rnew c t → R c t) :
    constraintDiagram scope X Rnew ⟶ constraintDiagram scope X R where
  app := fun j => match j with
    | .var _ => id
    | .constraint c => fun t => ⟨t.val, h c t.val t.property⟩
  naturality := by intro i j f; cases f <;> rfl

theorem refinement_preserves_compatibility
    (Rnew : ∀ c, LocalTuple scope X c → Prop)
    (h : ∀ c t, Rnew c t → R c t) {x : ∀ v, X v}
    (hx : Good scope X Rnew x) : Good scope X R x :=
  fun c => h c _ (hx c)

/-- The natural transformation induces the actual limit map, fixing all variables. -/
theorem refinement_limit_variables
    (Rnew : ∀ c, LocalTuple scope X c → Prop)
    (h : ∀ c t, Rnew c t → R c t)
    (z : limit (constraintDiagram scope X Rnew)) (v : V) :
    limit.π (constraintDiagram scope X R) (.var v)
      (limMap (refinement scope X R Rnew h) z) =
    limit.π (constraintDiagram scope X Rnew) (.var v) z := by
  have hh := congrFun (limMap_π (refinement scope X R Rnew h) (.var v)) z
  exact hh

/-- Strengthening embeds the new global solution set into the old one. -/
theorem refinement_limit_injective
    (Rnew : ∀ c, LocalTuple scope X c → Prop)
    (h : ∀ c t, Rnew c t → R c t) :
    Function.Injective (limMap (refinement scope X R Rnew h)) := by
  intro z z' hz
  apply (compatibleAssignments_equiv_limit scope X Rnew).injective
  apply Subtype.ext
  funext v
  simp only [compatibleAssignments_variable]
  rw [← refinement_limit_variables scope X R Rnew h z v,
    ← refinement_limit_variables scope X R Rnew h z' v, hz]

section RepairFiber

variable [DecidableEq V] (a : ∀ v, X v) (good : (∀ v, X v) → Prop) (U : Finset V)

def solutionRestriction : {x : ∀ v, X v // good x} → (∀ v : {v // v ∈ U}, X v.val) :=
  fun x v => x.val v.val

def fixedValues : PUnit.{u + 1} → (∀ v : {v // v ∈ U}, X v.val) := fun _ v => a v.val

/-- The explicit fiber keeps a new solution together with equality to every frozen old value. -/
def repairFiber_equiv_explicitPullback :
    {y : ∀ v, X v // good y ∧ ∀ v ∈ U, y v = a v} ≃
    Types.PullbackObj (solutionRestriction X good U) (fixedValues X a U) where
  toFun y := ⟨(⟨y.val, y.property.1⟩, PUnit.unit), by
    funext v
    exact y.property.2 v.val v.property⟩
  invFun z := ⟨z.val.1.val, z.val.1.property, by
    intro v hv
    exact congrFun z.property ⟨v, hv⟩⟩
  left_inv y := by apply Subtype.ext; rfl
  right_inv z := by apply Subtype.ext; cases z.val.2; rfl

/-- B1: this is an equivalence with the actual categorical pullback, not an analogy. -/
noncomputable def repairFiber_equiv_pullback :
    {y : ∀ v, X v // good y ∧ ∀ v ∈ U, y v = a v} ≃
    pullback (solutionRestriction X good U) (fixedValues X a U) :=
  (repairFiber_equiv_explicitPullback X a good U).trans
    (Types.pullbackIsoPullback (solutionRestriction X good U) (fixedValues X a U)).toEquiv.symm

omit [DecidableEq V] in
/-- The categorical fiber is tied to the repair predicate used by the main duality. -/
theorem extendable_iff_pullback_nonempty :
    Extendable a good U ↔
      Nonempty (pullback (solutionRestriction X good U) (fixedValues X a U)) := by
  constructor
  · rintro ⟨y, hy, hf⟩
    exact ⟨repairFiber_equiv_pullback X a good U ⟨y, hy, hf⟩⟩
  · rintro ⟨z⟩
    let y := (repairFiber_equiv_pullback X a good U).symm z
    exact ⟨y.val, y.property⟩

/-- A/B bridge: this actual categorical pullback has an element exactly when
permissions meet every minimal frozen obstruction. -/
theorem permitted_pullback_iff_hits [Fintype V] (P : Finset V) :
    Nonempty (pullback
      (solutionRestriction X good (Finset.univ \ P))
      (fixedValues X a (Finset.univ \ P))) ↔ HitsAll a good P :=
  (extendable_iff_pullback_nonempty X a good (Finset.univ \ P)).symm.trans
    (repair_iff_hits_minimal_obstructions a good P)

end RepairFiber

section CommonCore

variable {D : Type} {K : Type u} (T : D → Type u) (Accept : ∀ d, K → T d → Prop)

/-- Each domain keeps its own adapter, but its map to the common kernel is explicit. -/
def commonCoreDiagram :
    @Functor (Node (V := PUnit) (C := D) (fun _ _ => True)) (incidenceCategory (fun _ _ => True))
      (Type u) inferInstance :=
  incidenceDiagram (fun _ _ => True) (fun _ : PUnit => K)
    (fun d => {p : K × T d // Accept d p.1 p.2})
    (fun _ _ _ p => p.val.1)

abbrev CommonDesign := {p : K × (∀ d, T d) // ∀ d, Accept d p.1 (p.2 d)}

def commonCoreSectionsEquiv :
    (commonCoreDiagram T Accept).sections ≃ CommonDesign T Accept where
  toFun s := ⟨(s.val (.var PUnit.unit), fun d => (s.val (.constraint d)).val.2), by
    intro d
    have h := s.property (Arrow.project d PUnit.unit trivial)
    change (s.val (.constraint d)).val.1 = s.val (.var PUnit.unit) at h
    rw [← h]
    exact (s.val (.constraint d)).property⟩
  invFun p := ⟨(fun j => match j with
    | .var _ => p.val.1
    | .constraint d => ⟨(p.val.1, p.val.2 d), p.property d⟩), by
      intro i j f
      cases f <;> rfl⟩
  left_inv s := by
    apply Subtype.ext
    funext j
    cases j with
    | var v => cases v; rfl
    | constraint d =>
      apply Subtype.ext
      apply Prod.ext
      · exact (s.property (Arrow.project d PUnit.unit trivial)).symm
      · rfl
  right_inv p := by apply Subtype.ext; rfl

/-- A4: a genuine wide fiber-product diagram retains both the shared core and every adapter. -/
noncomputable def commonCore_equiv_limit :
    limit (commonCoreDiagram T Accept) ≃ CommonDesign T Accept :=
  (Types.limitEquivSections _).trans (commonCoreSectionsEquiv T Accept)

theorem commonCore_iff_intersection :
    (∃ k : K, ∀ d, ∃ t : T d, Accept d k t) ↔
    (∃ k : K, ∀ d, k ∈ {k | ∃ t : T d, Accept d k t}) := Iff.rfl

theorem commonCore_limit_nonempty_iff :
    Nonempty (limit (commonCoreDiagram T Accept)) ↔
    ∃ k : K, ∀ d, ∃ t : T d, Accept d k t := by
  classical
  constructor
  · rintro ⟨z⟩
    let p := commonCore_equiv_limit T Accept z
    exact ⟨p.val.1, fun d => ⟨p.val.2 d, p.property d⟩⟩
  · rintro ⟨k, hk⟩
    choose t ht using hk
    exact ⟨(commonCore_equiv_limit T Accept).symm ⟨(k,t), ht⟩⟩

/-- Individually satisfiable domains need not admit one common core. -/
theorem local_cores_not_common :
    (∀ d : Bool, ∃ k : Bool, ∃ _t : Unit, k = d) ∧
    ¬ ∃ k : Bool, ∀ d : Bool, ∃ _t : Unit, k = d := by
  decide

end CommonCore

end Categorical

namespace Gluing

/-- A cycle with `n+1` vertices: `n` equality edges and one inequality edge. -/
def cycleEdge {n : ℕ} (x : Fin (n+1) → Bool) (i : Fin (n+1)) : Prop :=
  if h : i.val < n then x i = x ⟨i.val+1, by omega⟩
  else x i ≠ x ⟨0, by omega⟩

theorem cycle_equalities_constant {n : ℕ} (x : Fin (n+1) → Bool)
    (h : ∀ i : Fin n, x i.castSucc = x i.succ) :
    ∀ i, x i = x ⟨0, by omega⟩ := by
  intro i
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero => rfl
  | succ i ih =>
    have ilt : i < n := by omega
    have hh := h ⟨i, ilt⟩
    exact hh.symm.trans (ih (by omega))

/-- The whole cycle is inconsistent, however long it is. -/
theorem cycle_no_global {n : ℕ} :
    ¬ ∃ x : Fin (n+1) → Bool, ∀ i, cycleEdge x i := by
  rintro ⟨x, hx⟩
  have heq : ∀ i : Fin n, x i.castSucc = x i.succ := by
    intro i
    simpa [cycleEdge, i.isLt] using hx i.castSucc
  have hlast := hx ⟨n, by omega⟩
  simp only [cycleEdge, lt_self_iff_false, ↓reduceDIte] at hlast
  exact hlast (cycle_equalities_constant x heq _)

/-- Deleting any one constraint admits a concrete step-function assignment. -/
theorem cycle_delete_one_feasible {n : ℕ} (k : Fin (n+1)) :
    ∃ x : Fin (n+1) → Bool, ∀ i, i ≠ k → cycleEdge x i := by
  classical
  refine ⟨fun v => decide (v.val ≤ k.val), ?_⟩
  intro i hik
  unfold cycleEdge
  split_ifs with hi
  · have hne : i.val ≠ k.val := fun h => hik (Fin.ext h)
    have he : (i.val ≤ k.val) ↔ (i.val+1 ≤ k.val) := by omega
    simp only [he]
  · have hieq : i.val = n := by omega
    have hk : k.val < n := by
      have hne : i.val ≠ k.val := fun h => hik (Fin.ext h)
      omega
    simp only [show ¬ i.val ≤ k.val by omega, decide_false,
      show 0 ≤ k.val by omega, decide_true]
    decide

/-- A2, arbitrary size: every proper subfamily is feasible. -/
theorem proper_subfamilies_feasible_cycle {n : ℕ}
    (I : Finset (Fin (n+1))) (hI : I ≠ Finset.univ) :
    ∃ x : Fin (n+1) → Bool, ∀ i ∈ I, cycleEdge x i := by
  classical
  have hk : ∃ k : Fin (n+1), k ∉ I := by
    by_contra h
    push_neg at h
    exact hI (Finset.eq_univ_of_forall h)
  obtain ⟨k, hk⟩ := hk
  obtain ⟨x, hx⟩ := cycle_delete_one_feasible k
  exact ⟨x, fun i hi => hx i (by intro he; subst i; exact hk hi)⟩

/-- Every individual edge can extend either chosen endpoint value. -/
def edgeRelation (i : Fin 3) (a b : Bool) : Prop := if i = 2 then a ≠ b else a = b

theorem triangle_endpoint_surjectivity :
    (∀ i : Fin 3, ∀ a : Bool, ∃ b : Bool, edgeRelation i a b) ∧
    (∀ i : Fin 3, ∀ b : Bool, ∃ a : Bool, edgeRelation i a b) := by
  unfold edgeRelation
  decide

/-- Local surjectivity and every two constraints do not imply global compatibility. -/
theorem localSurjectivity_not_globalConsistency :
    ((∀ i : Fin 3, ∀ a : Bool, ∃ b : Bool, edgeRelation i a b) ∧
      (∀ i : Fin 3, ∀ b : Bool, ∃ a : Bool, edgeRelation i a b)) ∧
    (∀ k : Fin 3, ∃ x : Fin 3 → Bool, ∀ i, i ≠ k → cycleEdge x i) ∧
    (¬ ∃ x : Fin 3 → Bool, ∀ i, cycleEdge x i) := by
  exact ⟨triangle_endpoint_surjectivity,
    fun k => cycle_delete_one_feasible k, cycle_no_global⟩

/-- Full scopes retain isolated and unused variables explicitly; the predicate reads its edge. -/
def cycleDiagram (n : ℕ) :=
  Categorical.constraintDiagram (V := Fin (n+1)) (C := Fin (n+1))
    (fun _ _ => True) (fun _ => Bool)
    (fun c t => cycleEdge (fun v => t ⟨v, trivial⟩) c)

/-- Applying A1: the cycle has an existing but empty categorical limit. -/
theorem cycle_limit_empty (n : ℕ) :
    ¬ Nonempty (CategoryTheory.Limits.limit (cycleDiagram n)) := by
  intro h
  have hx := (Categorical.compatibleAssignments_nonempty_iff _ _ _).mp h
  exact cycle_no_global hx

section Forest

variable {n : ℕ} (X : Fin n → Type u)
    (parent : ∀ v : Fin n, Option (Fin v.val))

/-- The parent index is strictly smaller by its type. -/
def parentVertex (v : Fin n) (p : Fin v.val) : Fin n :=
  ⟨p.val, lt_trans p.isLt v.isLt⟩

variable (R : ∀ v (p : Fin v.val), X (parentVertex v p) → X v → Prop)
    (root : ∀ v, parent v = none → Nonempty (X v))
    (extend : ∀ v p, parent v = some p →
      ∀ xp : X (parentVertex v p), ∃ xv : X v, R v p xp xv)

/-- Recursive construction selects roots and then a permitted extension of each parent. -/
noncomputable def forestValue (v : Fin n) : X v :=
  match hp : parent v with
  | none => Classical.choice (root v hp)
  | some p => Classical.choose (extend v p hp
      (forestValue (parentVertex v p)))
termination_by v.val
decreasing_by exact p.isLt

include root extend

/-- A3: rooted forests glue when every parent value admits an allowed child extension. -/
theorem acyclic_gluing_with_surjective_extensions :
    ∃ x : ∀ v, X v, ∀ v p, parent v = some p →
      R v p (x (parentVertex v p)) (x v) := by
  refine ⟨forestValue X parent R root extend, ?_⟩
  intro v p hp
  have hv : forestValue X parent R root extend v =
      Classical.choose (extend v p hp
        (forestValue X parent R root extend (parentVertex v p))) := by
    rw [forestValue]
    split
    next hnone =>
      exact False.elim (Option.noConfusion (hnone.symm.trans hp))
    next p' hsome =>
      have he : p' = p := Option.some.inj (hsome.symm.trans hp)
      subst p'
      rfl
  rw [hv]
  exact Classical.choose_spec (extend v p hp
    (forestValue X parent R root extend (parentVertex v p)))

/-- The generic limit equivalence transfers the constructed forest solution to a limit. -/
theorem acyclic_gluing_limit_nonempty :
    Nonempty (CategoryTheory.Limits.limit
      (Categorical.constraintDiagram
        (V := Fin n) (C := {vp : Σ v : Fin n, Fin v.val // parent vp.1 = some vp.2})
        (fun _ _ => True) X
        (fun c t => R c.val.1 c.val.2
          (t ⟨parentVertex c.val.1 c.val.2, trivial⟩)
          (t ⟨c.val.1, trivial⟩)))) := by
  apply (Categorical.compatibleAssignments_nonempty_iff _ _ _).mpr
  obtain ⟨x, hx⟩ := acyclic_gluing_with_surjective_extensions X parent R root extend
  exact ⟨x, fun c => hx c.val.1 c.val.2 c.property⟩

end Forest

/-- Two nonempty edge relations on a tree can demand incompatible values at their root. -/
theorem tree_nonempty_edges_not_enough :
    (∃ r _a : Bool, r = false) ∧ (∃ r _b : Bool, r = true) ∧
    ¬ ∃ r _a _b : Bool, r = false ∧ r = true := by
  decide

end Gluing
end CreationBarriers
