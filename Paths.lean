import CreationBarriers.Repair
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith

/-!
# Research paths, permissions, costs, and incentive gaps

These are conditional statements about an explicitly supplied transition model.
A missing edge is not evidence that an institution forbids that transition in
reality. Approval acquisition and alternative routes must be represented when
available. Natural-number costs are modeled units, not measured person-hours.
-/

namespace CreationBarriers

universe u v s

/-- Finite research paths, including the empty path. Intermediate states need not
satisfy the final acceptance condition. -/
inductive ResearchReachable {S : Type s} (step : S → S → Prop) (start : S) : S → Prop
  | refl : ResearchReachable step start start
  | tail {middle finish : S} : ResearchReachable step start middle →
      step middle finish → ResearchReachable step start finish

/-- Adding permitted transitions cannot destroy reachability. -/
theorem restrictedReachability_mono {S : Type s} {restricted technical : S → S → Prop}
    (hsub : ∀ {a b}, restricted a b → technical a b) {start finish : S}
    (h : ResearchReachable restricted start finish) :
    ResearchReachable technical start finish := by
  induction h with
  | refl => exact .refl
  | tail _ edge ih => exact .tail ih (hsub edge)

/-- A closed set contains the start, excludes every goal, and is invariant under
all transitions of the specified model. -/
def ClosedCut {S : Type s} (step : S → S → Prop) (start : S)
    (goal cut : S → Prop) : Prop :=
  cut start ∧ (∀ x, cut x → ¬goal x) ∧
    ∀ x y, cut x → step x y → cut y

/-- Any finite path remains inside a closed set. -/
theorem reachable_mem_closed {S : Type s} {step : S → S → Prop}
    {start finish : S} {cut : S → Prop} (hstart : cut start)
    (hclosed : ∀ x y, cut x → step x y → cut y)
    (h : ResearchReachable step start finish) : cut finish := by
  induction h with
  | refl => exact hstart
  | tail _ hedge ih => exact hclosed _ _ ih hedge

/-- Exact obstruction certificate: unreachability is equivalent to a closed cut.
The reverse direction does not require a finite state space. -/
theorem unreachable_iff_closedCut {S : Type s} (step : S → S → Prop)
    (start : S) (goal : S → Prop) :
    (¬∃ finish, ResearchReachable step start finish ∧ goal finish) ↔
      ∃ cut : S → Prop, ClosedCut step start goal cut := by
  constructor
  · intro h
    refine ⟨ResearchReachable step start, .refl, ?_, ?_⟩
    · intro x hx hg
      exact h ⟨x, hx, hg⟩
    · intro x y hx hedge
      exact .tail hx hedge
  · rintro ⟨cut, hs, hg, hc⟩ ⟨finish, hp, hf⟩
    exact hg finish (reachable_mem_closed hs hc hp) hf

/-- Decidable closed-cut certificate on a finite state space. -/
def checkClosedCut {S : Type s} [Fintype S] [DecidableEq S]
    (step : S → S → Prop) [DecidableRel step] (start : S)
    (goal : S → Prop) [DecidablePred goal] (cut : Finset S) : Bool :=
  decide (start ∈ cut ∧ (∀ x, x ∈ cut → ¬goal x) ∧
    ∀ x y, x ∈ cut → step x y → y ∈ cut)

@[simp] theorem checkClosedCut_eq_true {S : Type s} [Fintype S] [DecidableEq S]
    (step : S → S → Prop) [DecidableRel step] (start : S)
    (goal : S → Prop) [DecidablePred goal] (cut : Finset S) :
    checkClosedCut step start goal cut = true ↔
      ClosedCut step start goal (fun x => x ∈ cut) := by
  simp [checkClosedCut, ClosedCut]

/-- Exhaustive finite decision procedure. It searches all subsets for a cut;
no polynomial running-time claim is made. -/
def checkUnreachable {S : Type s} [Fintype S] [DecidableEq S]
    (step : S → S → Prop) [DecidableRel step] (start : S)
    (goal : S → Prop) [DecidablePred goal] : Bool :=
  decide (∃ cut : Finset S, checkClosedCut step start goal cut = true)

/-- Soundness and completeness of the executable finite cut search. -/
theorem checkUnreachable_correct {S : Type s} [Fintype S] [DecidableEq S]
    (step : S → S → Prop) [DecidableRel step] (start : S)
    (goal : S → Prop) [DecidablePred goal] :
    checkUnreachable step start goal = true ↔
      ¬∃ finish, ResearchReachable step start finish ∧ goal finish := by
  simp only [checkUnreachable, decide_eq_true_eq]
  constructor
  · rintro ⟨cut, hc⟩
    exact (unreachable_iff_closedCut step start goal).2
      ⟨fun x => x ∈ cut, (checkClosedCut_eq_true step start goal cut).1 hc⟩
  · intro h
    classical
    obtain ⟨cut, hc⟩ := (unreachable_iff_closedCut step start goal).1 h
    refine ⟨Finset.univ.filter cut, ?_⟩
    apply (checkClosedCut_eq_true step start goal _).2
    simpa only [ClosedCut, Finset.mem_filter, Finset.mem_univ, true_and] using hc

/-- Paths with the exact sum of transition costs. Repeated work is charged on
every occurrence; endpoint changes only provide a lower bound on this sum. -/
inductive CostedPath {S : Type s} (step : S → S → Prop) (edgeCost : S → S → ℕ)
    (start : S) : S → ℕ → Prop
  | refl : CostedPath step edgeCost start start 0
  | tail {middle finish : S} {spent : ℕ} :
      CostedPath step edgeCost start middle spent → step middle finish →
      CostedPath step edgeCost start finish (spent + edgeCost middle finish)

/-- Erasing costs preserves the underlying path. -/
theorem CostedPath.reachable {S : Type s} {step : S → S → Prop}
    {edgeCost : S → S → ℕ} {start finish : S} {spent : ℕ}
    (h : CostedPath step edgeCost start finish spent) :
    ResearchReachable step start finish := by
  induction h with
  | refl => exact .refl
  | tail _ edge ih => exact .tail ih edge

/-- Every finite path has a total cost under a given cost function. -/
theorem reachable_has_cost {S : Type s} {step : S → S → Prop}
    (edgeCost : S → S → ℕ) {start finish : S}
    (h : ResearchReachable step start finish) :
    ∃ spent, CostedPath step edgeCost start finish spent := by
  induction h with
  | refl => exact ⟨0, .refl⟩
  | tail _ edge ih =>
    obtain ⟨spent, hp⟩ := ih
    exact ⟨_, .tail hp edge⟩

section RepairPaths

variable {V : Type u} [Fintype V] [DecidableEq V] {X : V → Type v}

/-- A permitted path changes only permitted coordinates, and its endpoint repair
cost is no larger than its total transition cost. The edge-cost lower bound and
the permission set fixed for the whole path are explicit hypotheses. -/
theorem costedPath_repair_bound {S : Type s} {step : S → S → Prop}
    {edgeCost : S → S → ℕ} (design : S → ∀ z, X z) (w : V → ℕ)
    (permitted : Finset V)
    (hperm : ∀ {p q}, step p q → Diff (design p) (design q) ⊆ permitted)
    (hcost : ∀ {p q}, step p q → Cost w (design p) (design q) ≤ edgeCost p q)
    {start finish : S} {spent : ℕ}
    (path : CostedPath step edgeCost start finish spent) :
    Diff (design start) (design finish) ⊆ permitted ∧
      Cost w (design start) (design finish) ≤ spent := by
  induction path with
  | refl =>
    constructor
    · simp [Diff]
    · simp [Cost, Weight, Diff]
  | @tail middle finish spent path hedge ih =>
    constructor
    · intro z hz
      have hz' := Diff_trans_subset (design start) (design middle) (design finish) hz
      rcases Finset.mem_union.mp hz' with hleft | hright
      · exact ih.1 hleft
      · exact hperm hedge hright
    · exact (Cost_triangle w (design start) (design middle) (design finish)).trans
        (Nat.add_le_add ih.2 (hcost hedge))

/-- E1: every successful budget-bounded permitted research path yields a
permitted weighted hitting set for the new acceptance condition. This applies
also when `good` is a robust conjunction over indistinguishable tasks. -/
theorem reachableRepair_requires_permitted_hittingSet
    {S : Type s} {step : S → S → Prop} {edgeCost : S → S → ℕ}
    (design : S → ∀ z, X z) (w : V → ℕ) (permitted : Finset V)
    (good : (∀ z, X z) → Prop)
    (hperm : ∀ {p q}, step p q → Diff (design p) (design q) ⊆ permitted)
    (hcost : ∀ {p q}, step p q → Cost w (design p) (design q) ≤ edgeCost p q)
    {start finish : S} {spent budget : ℕ}
    (path : CostedPath step edgeCost start finish spent)
    (hgood : good (design finish)) (hbudget : spent ≤ budget) :
    ∃ hit, hit ⊆ permitted ∧ HitsAll (design start) good hit ∧ Weight w hit ≤ budget := by
  have bound := costedPath_repair_bound design w permitted hperm hcost path
  exact (budgetRepair_iff_weightedHittingSet (design start) good w permitted budget).1
    ⟨design finish, hgood, bound.1, bound.2.trans hbudget⟩

/-- Contrapositive of E1. All transitions, including approval or funding actions,
must already be included in `step`; otherwise the model is incomplete. -/
theorem no_permitted_hittingSet_blocks_paths
    {S : Type s} {step : S → S → Prop} {edgeCost : S → S → ℕ}
    (design : S → ∀ z, X z) (w : V → ℕ) (permitted : Finset V)
    (good : (∀ z, X z) → Prop)
    (hperm : ∀ {p q}, step p q → Diff (design p) (design q) ⊆ permitted)
    (hcost : ∀ {p q}, step p q → Cost w (design p) (design q) ≤ edgeCost p q)
    (start : S) (budget : ℕ)
    (hno : ¬∃ hit, hit ⊆ permitted ∧ HitsAll (design start) good hit ∧
      Weight w hit ≤ budget) :
    ¬∃ finish spent, CostedPath step edgeCost start finish spent ∧
      good (design finish) ∧ spent ≤ budget := by
  rintro ⟨finish, spent, hp, hg, hb⟩
  exact hno (reachableRepair_requires_permitted_hittingSet
    design w permitted good hperm hcost hp hg hb)

/-- E2: in the explicitly unrestricted direct-repair model, the hitting-set
condition is both necessary and sufficient for a successful budgeted path. -/
theorem directRepair_complete_iff (a : ∀ z, X z) (good : (∀ z, X z) → Prop)
    (w : V → ℕ) (permitted : Finset V) (budget : ℕ) :
    (∃ y spent, CostedPath (fun x y => Diff x y ⊆ permitted) (Cost w) a y spent ∧
      good y ∧ spent ≤ budget) ↔
    (∃ hit, hit ⊆ permitted ∧ HitsAll a good hit ∧ Weight w hit ≤ budget) := by
  constructor
  · rintro ⟨y, spent, hp, hg, hb⟩
    exact reachableRepair_requires_permitted_hittingSet
      (fun x => x) w permitted good (fun h => h) (fun _ => le_rfl) hp hg hb
  · intro hh
    obtain ⟨y, hg, hperm, hb⟩ :=
      (budgetRepair_iff_weightedHittingSet a good w permitted budget).2 hh
    refine ⟨y, Cost w a y, ?_, hg, hb⟩
    have empty : CostedPath (fun x y => Diff x y ⊆ permitted) (Cost w) a a 0 := .refl
    simpa using CostedPath.tail empty hperm

end RepairPaths

namespace PathExamples

/-- Three stages, representing designs 00, 01, and 11. -/
def technicalStep (a b : Fin 3) : Prop :=
  (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)

def restrictedStep (a b : Fin 3) : Prop := a = 0 ∧ b = 1

instance : DecidableRel technicalStep := fun a b =>
  inferInstanceAs (Decidable ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)))
instance : DecidableRel restrictedStep := fun a b =>
  inferInstanceAs (Decidable (a = 0 ∧ b = 1))

/-- The final technical state exists and is technically reachable, but the
restricted relation cannot reach it. -/
theorem technical_reachable_but_restricted_unreachable :
    ResearchReachable technicalStep 0 2 ∧
    ¬ResearchReachable restrictedStep 0 2 := by
  constructor
  · exact .tail (.tail .refl (Or.inl ⟨rfl, rfl⟩)) (Or.inr ⟨rfl, rfl⟩)
  · intro hp
    have h := reachable_mem_closed (cut := fun x : Fin 3 => x ≠ 2)
      (by decide) (by
        intro x y _ edge
        rcases edge with ⟨_, rfl⟩
        decide) hp
    exact h rfl

/-- The finite certificate checker confirms the same blocked path. -/
theorem restricted_cut_check :
    checkUnreachable restrictedStep 0 (fun x : Fin 3 => x = 2) = true := by
  decide

/-- Adding the missing research permission restores the path at cost two. -/
theorem delegation_can_restore_path :
    CostedPath technicalStep (fun _ _ => 1) 0 2 2 := by
  exact .tail (.tail .refl (Or.inl ⟨rfl, rfl⟩)) (Or.inr ⟨rfl, rfl⟩)

/-- An actual two-coordinate design interpretation of the three stages. -/
def stageDesign (stage : Fin 3) (coordinate : Bool) : Bool :=
  if stage = 0 then false else if stage = 1 then coordinate else true

/-- Endpoint repair costs two unit-weight changes, independently of which
research edges the organization permits. -/
theorem endpoint_repair_cost :
    Cost (fun _ : Bool => 1) (stageDesign 0) (stageDesign 2) = 2 := by
  have hd : Diff (stageDesign 0) (stageDesign 2) = Finset.univ := by
    ext coordinate
    simp [stageDesign]
  rw [Cost, hd]
  simp [Weight]

/-- Actual bounded endpoint feasibility does not suffice for path feasibility.
This uses the same `CostedPath` API as the integrated repair theorems. -/
theorem endpointFeasible_not_pathFeasible :
    (∃ y : Bool → Bool, y = stageDesign 2 ∧
      Diff (stageDesign 0) y ⊆ Finset.univ ∧
      Cost (fun _ => 1) (stageDesign 0) y ≤ 2) ∧
    ¬∃ spent, CostedPath restrictedStep (fun _ _ => 1) 0 2 spent := by
  constructor
  · exact ⟨stageDesign 2, rfl, Finset.subset_univ _,
      le_of_eq endpoint_repair_cost⟩
  · rintro ⟨spent, hp⟩
    exact technical_reachable_but_restricted_unreachable.2 hp.reachable

/-- The cost-lower-bound hypothesis in E1 is essential. Free model edges can
change two coordinates without incurring two modeled units. -/
theorem cheap_edges_violate_cost_bound :
    CostedPath technicalStep (fun _ _ => 0) 0 2 0 ∧
      0 < Cost (fun _ : Bool => 1) (stageDesign 0) (stageDesign 2) := by
  refine ⟨?_, ?_⟩
  · exact .tail (.tail .refl (Or.inl ⟨rfl, rfl⟩)) (Or.inr ⟨rfl, rfl⟩)
  · rw [endpoint_repair_cost]
    decide

/-- Approval is a state transition, not a freely writable boolean certificate.
The example includes an explicit approval-acquisition edge with unit cost. -/
def approvalStep (a b : Fin 3 × Bool) : Prop :=
  (a = (0, false) ∧ b = (1, false)) ∨
  (a = (1, false) ∧ b = (1, true)) ∨
  (a = (1, true) ∧ b = (2, true))

/-- Initial absence of approval need not be a permanent impossibility. -/
theorem approval_acquisition_restores_path :
    CostedPath approvalStep (fun _ _ => 1) (0, false) (2, true) 3 := by
  exact .tail (.tail (.tail .refl (Or.inl ⟨rfl, rfl⟩))
    (Or.inr (Or.inl ⟨rfl, rfl⟩))) (Or.inr (Or.inr ⟨rfl, rfl⟩))

/-- The unapproved completion shortcut is not an edge of this model. -/
theorem approval_shortcut_forbidden :
    ¬approvalStep (1, false) (2, false) := by
  unfold approvalStep
  decide

end PathExamples

namespace Economics

/-- One-period incremental private and social utilities. -/
def privateNet (internal external recovery cost : ℚ) : ℚ :=
  internal + recovery * external - cost

def socialNet (internal external cost : ℚ) : ℚ :=
  internal + external - cost

/-- A midpoint construction exhibits the private-stop / social-continue gap.
With nonnegative internal benefits the constructed cost is strictly positive.
This describes one investment option, not every strategy of an organization. -/
theorem privateStop_socialContinue_possible (internal external recovery : ℚ)
    (hrange : 0 ≤ recovery ∧ recovery < 1) (hexternal : 0 < external) :
    ∃ cost : ℚ,
      privateNet internal external recovery cost < 0 ∧
      0 < socialNet internal external cost ∧
      internal + recovery * external < cost ∧
      cost < internal + external ∧
      (0 ≤ internal → 0 < cost) := by
  have hgap : 0 < (1 - recovery) * external :=
    mul_pos (sub_pos.mpr hrange.2) hexternal
  have hproduct : 0 ≤ recovery * external :=
    mul_nonneg hrange.1 (le_of_lt hexternal)
  refine ⟨(internal + recovery * external + (internal + external)) / 2,
    ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [privateNet]
    linarith
  · dsimp [socialNet]
    linarith
  · linarith
  · linarith
  · intro hinteral
    linarith

/-- Holding costs and benefits fixed, better private recovery weakly raises
private net benefit. -/
theorem privateNet_mono_recovery (internal external cost a b : ℚ)
    (hexternal : 0 ≤ external) (hab : a ≤ b) :
    privateNet internal external a cost ≤ privateNet internal external b cost := by
  have h := mul_le_mul_of_nonneg_right hab hexternal
  dsimp [privateNet]
  linarith

@[simp] theorem full_recovery_removes_gap (internal external cost : ℚ) :
    privateNet internal external 1 cost = socialNet internal external cost := by
  simp [privateNet, socialNet]

@[simp] theorem zero_external_removes_gap (internal recovery cost : ℚ) :
    privateNet internal 0 recovery cost = socialNet internal 0 cost := by
  simp [privateNet, socialNet]

/-- A strict private/social sign gap is impossible at full recovery. -/
theorem no_gap_at_full_recovery (internal external cost : ℚ) :
    ¬(privateNet internal external 1 cost < 0 ∧
      0 < socialNet internal external cost) := by
  simp only [full_recovery_removes_gap]
  exact fun h => (lt_asymm h.1 h.2)

end Economics

end CreationBarriers
