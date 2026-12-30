import Twelve
/-!
# Breakdown by direct Yukawa permission

The 12 exceptional records split according to which Yukawa is directly neutral.
The full filter and the intersection with a direct-top requirement are distinct.
-/
namespace CyclicDelay.Report
open SuperSymmetry.SU5 SuperSymmetry.SU5.ChargeSpectrum SuperSymmetry.SU5.PotentialTerm
open Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def keepTop (x : ChargeSpectrum A) := x.AllowsTerm topYukawa
def keepBottom (x : ChargeSpectrum A) := x.AllowsTerm bottomYukawa

instance (x : ChargeSpectrum A) : Decidable (keepTop x) := by unfold keepTop; infer_instance
instance (x : ChargeSpectrum A) : Decidable (keepBottom x) := by unfold keepBottom; infer_instance

private lemma filter_extra {α : Type} [DecidableEq α] (s t : Finset α)
    (p : α → Prop) [DecidablePred p] (hd : Disjoint s t) :
    (s ∪ t).filter p \ s.filter p = t.filter p := by
  ext x
  have hdis : x ∈ s → x ∈ t → False := fun h₁ h₂ => (disjoint_left.mp hd) h₁ h₂
  simp only [mem_sdiff,mem_filter,mem_union]
  tauto

lemma top_subset :
    (ZModCharges 12).filter keepTop \ (records 12 Protected).filter keepTop =
       late.filter keepTop := by
  rw [split_twelve]
  exact filter_extra _ _ keepTop disjoint_twelve

lemma top_count :
    ((ZModCharges 12).filter keepTop \ (records 12 Protected).filter keepTop).card = 4 := by
  rw [top_subset]
  decide +kernel

lemma direct_split :
    (late.filter keepTop).card = 4 ∧ (late.filter keepBottom).card = 4 ∧
    (late.filter (fun x => keepTop x ∧ keepBottom x)).card = 0 ∧
    (late.filter (fun x => ¬keepTop x ∧ ¬keepBottom x)).card = 4 := by
  decide +kernel

lemma arbitrary_with_top (L : ℕ) :
    ∃ (n : ℕ) (_ : NeZero n) (x : ChargeSpectrum (ZMod n)),
      x.IsComplete ∧ x.AllowsTerm topYukawa ∧ ¬x.IsPhenoConstrained ∧
      ¬x.YukawaGeneratesDangerousAtLevel L ∧ x.YukawaGeneratesDangerousAtLevel (L+1) := by
  refine ⟨10 * (L+1+1), inferInstance, family (L+1), ?_, ?_,
    delay_direct _ (by omega), (delay_iff _ _).not.mpr (by omega), (delay_iff _ _).mpr le_rfl⟩
  · simp [family,single,IsComplete]
  · simp [family,single,allowsTerm_iff_zero_mem_ofPotentialTerm',ofPotentialTerm']
    ring

end CyclicDelay.Report
