import CreationBarriers.Repair
import ResponsibilityOS.ResponsibilityHandoff

/-!
# A bridge to the pinned public handoff model

The two design coordinates choose WHICH DATA TO RETAIN. They do not set the
truth of an authorization, an effect, or current evidence validity. The new goal
is exact replay of the upstream post-withdrawal verdict for all six profiles.
The existing keyed certificate is sufficient; the current joined rows alone are
not. This is an instance of repair theory, not a claim about research person-hours.
-/

namespace CreationBarriers.PublicBridge

open Finset ResponsibilityOS.Handoff
open ResponsibilityOS.Handoff.Example

abbrev Design := Fin 2 → Bool
abbrev CurrentRows := List (Key × Int × Int)
abbrev RightCertificate := Certificate Key Bool
abbrev View := Option CurrentRows × Option RightCertificate

def retain (d : Design) (p : Profile) : View :=
  (if d 0 then some (currentRows p) else none,
   if d 1 then some (summarize (rightRows p)) else none)

def target (p : Profile) : Option Bool := upperVerdict 3 (futureUpper p)

/-- Acceptance is specified through the original verdict, not by our preferred encoding. -/
def Good (d : Design) : Prop := ∃ decode : View → Option Bool,
  ∀ p, decode (retain d p) = target p

def oldDesign : Design := fun i => i == 0
def repairedDesign : Design := fun _ => true

/-- The old design already answers every query that factors through current rows.
This does not claim that all future queries factor through those rows. -/
theorem old_design_supports_current_row_queries {T : Type} (query : CurrentRows → T) :
    ∃ decode : View → T, ∀ p, decode (retain oldDesign p) = query (currentRows p) := by
  refine ⟨fun v => query (v.1.getD []), ?_⟩
  intro p
  simp [retain, oldDesign]

theorem retained_certificate_suffices (d : Design) (h : d 1 = true) : Good d := by
  refine ⟨fun v => match v.2 with
    | none => none
    | some cert => upperVerdict 3 (certificateUpper (summarize leftRows) cert keys afterWithdrawal), ?_⟩
  intro p
  simp [retain, h, target, futureUpper]

/-- This proof uses the upstream impossibility theorem, not a redefined lookalike. -/
theorem omitted_certificate_insufficient (d : Design) (h : d 1 = false) : ¬ Good d := by
  rintro ⟨decode, hdecode⟩
  apply current_rows_insufficient
  refine ⟨fun rows => decode (if d 0 then some rows else none, none), ?_⟩
  intro p
  simpa [retain, h, target] using hdecode p

theorem good_iff_keyed_certificate (d : Design) : Good d ↔ d 1 = true := by
  constructor
  · intro hg
    cases h : d 1 with
    | false => exact False.elim (omitted_certificate_insufficient d h hg)
    | true => rfl
  · exact retained_certificate_suffices d

theorem old_design_fails_new_goal : ¬ Good oldDesign :=
  omitted_certificate_insufficient oldDesign (by decide)

theorem repaired_design_passes : Good repairedDesign :=
  retained_certificate_suffices repairedDesign rfl

/-- The repaired verdict agrees with direct enumeration by the original upstream theorem. -/
theorem repaired_target_is_raw (p : Profile) :
    target p = upperVerdict 3
      (maximum (rawTotals leftRows (rightRows p) keys afterWithdrawal)) := by
  unfold target futureUpper
  rw [handoff_exact]

/-- Exact replay includes correct negative and empty-case outputs; success is
agreement with the target, not forcing a favorable verdict. -/
theorem repaired_verdict_matches_raw (p : Profile) :
    target p = rawVerdict 3 (rawTotals leftRows (rightRows p) keys afterWithdrawal) := by
  exact certified_verdict_exact leftRows (rightRows p) keys afterWithdrawal 3

theorem repair_diff : Diff oldDesign repairedDesign = ({1} : Finset (Fin 2)) := by
  ext i
  fin_cases i <;> simp [oldDesign, repairedDesign]

theorem repair_cost : Cost (fun _ => 1) oldDesign repairedDesign = 1 := by
  simp [Cost, repair_diff, Weight]

/-- Keeping the omitted keyed data omitted is a genuine frozen obstruction. -/
theorem keyed_coordinate_blocked :
    Blocked oldDesign Good ({1} : Finset (Fin 2)) := by
  rintro ⟨d, hg, hfix⟩
  have h1 := hfix 1 (by simp)
  have htrue := (good_iff_keyed_certificate d).1 hg
  have hfalse : d 1 = false := by simpa [oldDesign] using h1
  exact Bool.false_ne_true (hfalse.symm.trans htrue)

theorem keyed_coordinate_minimal :
    MinBlocked oldDesign Good ({1} : Finset (Fin 2)) := by
  refine ⟨keyed_coordinate_blocked, ?_⟩
  intro W hW
  have hempty : W = ∅ := by
    have hc := Finset.card_lt_card hW
    simp only [Finset.card_singleton] at hc
    exact Finset.card_eq_zero.1 (by omega)
  subst W
  intro hblocked
  exact hblocked ⟨repairedDesign, repaired_design_passes, by simp⟩

/-- Permission to retain coordinate 1 and a unit budget are exactly enough in this model. -/
theorem public_repair_iff (P : Finset (Fin 2)) (B : ℕ) :
    (∃ d, Good d ∧ Diff oldDesign d ⊆ P ∧ Cost (fun _ => 1) oldDesign d ≤ B) ↔
    1 ∈ P ∧ 1 ≤ B := by
  constructor
  · rintro ⟨d, hg, hp, hb⟩
    have h1 : (1 : Fin 2) ∈ Diff oldDesign d := by
      rw [mem_Diff]
      simp [oldDesign, (good_iff_keyed_certificate d).1 hg]
    refine ⟨hp h1, ?_⟩
    have hw : Weight (fun _ : Fin 2 => 1) {1} ≤ Cost (fun _ => 1) oldDesign d :=
      Weight_mono _ (by simpa using h1)
    have hlo : 1 ≤ Cost (fun _ => 1) oldDesign d := by simpa [Weight] using hw
    exact hlo.trans hb
  · rintro ⟨hp, hb⟩
    exact ⟨repairedDesign, repaired_design_passes,
      by simpa [repair_diff] using hp, by simpa [repair_cost] using hb⟩

/-- An actual application of the general weighted repair duality to the public target. -/
theorem public_hittingSet_iff (P : Finset (Fin 2)) (B : ℕ) :
    (∃ H, H ⊆ P ∧ HitsAll oldDesign Good H ∧ Weight (fun _ => 1) H ≤ B) ↔
    1 ∈ P ∧ 1 ≤ B :=
  (budgetRepair_iff_weightedHittingSet oldDesign Good (fun _ => 1) P B).symm.trans
    (public_repair_iff P B)

end CreationBarriers.PublicBridge
