import Orders
import Reduction

/-! The full Physlib predicate with the depth quantifier unrestricted. -/
namespace SuperSymmetry.SU5.ChargeSpectrum
open PotentialTerm
variable {n m : ℕ}

def Protected (x : ChargeSpectrum (ZMod n)) : Prop :=
  x.IsComplete ∧ ¬ x.IsPhenoConstrained ∧ ∀ l, ¬ x.YukawaGeneratesDangerousAtLevel l

def CanGenerate (x : ChargeSpectrum (ZMod n)) (T : PotentialTerm) : Prop :=
  ∃ a ∈ x.ofPotentialTerm' T, x.Reaches a

def Four (b t : ZMod m) : Prop :=
  b ≠ 0 ∧ 5*t ≠ 0 ∧ b+5*t ≠ 0 ∧ 2*b+5*t ≠ 0

lemma pairTests (b t : ZMod m) :
    0 ∉ (reducedPair (b+2*t) t).phenoConstrainingChargesSP ↔ Four b t := by
  simp [reducedPair, phenoConstrainingChargesSP, ofPotentialTerm',Four]
  grind

lemma pairK (b t : ZMod m) (h : Four b t) :
    ¬(reducedPair (b+2*t) t).IsPhenoConstrained := by
  simp [IsPhenoConstrained, allowsTerm_iff_zero_mem_ofPotentialTerm', reducedPair, ofPotentialTerm']
  unfold Four at h
  grind

lemma pairW (b t : ZMod m) :
    (reducedPair (b+2*t) t).AllowsTerm W3 ↔ 2*b = 0 := by
  simp [allowsTerm_iff_zero_mem_ofPotentialTerm', reducedPair, ofPotentialTerm']
  grind

variable [NeZero n] (x : ChargeSpectrum (ZMod n))
lemma protected_iff (hm : m ∣ n) (hg : x.yukawaGCD = m)
    (b t : ZMod m)
    (hp : x.map (ZMod.castHom hm (ZMod m)).toAddMonoidHom = reducedPair (b+2*t) t) :
    x.Protected ↔ Four b t := by
  have h := x.anyLevel_iff hm hg
  rw [hp] at h
  constructor
  · intro hx
    exact (pairTests b t).mp fun h0 => (not_exists.mpr hx.2.2) (h.mpr h0)
  · intro hb
    refine ⟨((reducedPair_exists_iff hm x).mp ⟨_,_,hp⟩).1, ?_, ?_⟩
    · apply not_isPhenoConstrained_of_map (f := (ZMod.castHom hm (ZMod m)).toAddMonoidHom)
      rw [hp]
      exact pairK b t hb
    · exact not_exists.mp (fun he => (pairTests b t).mpr hb (h.mp he))

lemma weinberg_iff (hm : m ∣ n) (hg : x.yukawaGCD = m)
    (b t : ZMod m)
    (hp : x.map (ZMod.castHom hm (ZMod m)).toAddMonoidHom = reducedPair (b+2*t) t) :
    x.CanGenerate W3 ↔ 2*b = 0 := by
  rw [CanGenerate,term_iff x hm hg,hp,pairW]

lemma allOrders (hm : m ∣ n) (hg : x.yukawaGCD = m) :
    x.Protected ↔ ∃ b t : ZMod m,
      x.map (ZMod.castHom hm (ZMod m)).toAddMonoidHom = reducedPair (b+2*t) t ∧ Four b t := by
  constructor
  · intro hx
    obtain ⟨f,t,hp⟩ := (reducedPair_exists_iff hm x).mpr ⟨hx.1,dvd_of_eq hg.symm⟩
    have p := x.protected_iff hm hg (f-2*t) t (by simpa using hp)
    exact ⟨f-2*t,t,by simpa using hp,p.mp hx⟩
  · rintro ⟨b,t,hp,hb⟩
    exact (x.protected_iff hm hg b t hp).mpr hb
end SuperSymmetry.SU5.ChargeSpectrum
