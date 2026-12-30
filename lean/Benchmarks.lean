import RSelection

/-! Checks on the charge data in Lee et al., arXiv:1102.3595, Tables 2.1 and 2.2.
No assumptions on anomaly cancellation are encoded in this file. -/
namespace RSelection
open SuperSymmetry.SU5 SuperSymmetry.SU5.ChargeSpectrum
open SuperSymmetry.SU5.PotentialTerm
variable {n : ℕ} [NeZero n]

/-- The two tests agree in the ordinary case r = 0. -/
lemma zero_shift (d u : ZMod n) (F T : Finset (ZMod n))
    (hF : F.Nonempty) (hT : T.Nonempty) :
    Avoids 0 d u F T ↔ (spec d u F T).Protected := by
  let x := spec d u F T
  have hc : x.IsComplete := by simp [x,spec,IsComplete,hF.ne_empty,hT.ne_empty]
  let m := x.yukawaGCD
  have hm : m ∣ n := Nat.gcd_dvd_left _ _
  have hv := x.anyLevel_iff hm (show x.yukawaGCD = m from rfl)
  rw [← Multiset.mem_toFinset,map_phenoConstrainingChargesSP_toFinset, Finset.mem_image] at hv
  simp only [Multiset.mem_toFinset,← x.reaches_iff hm (show x.yukawaGCD = m from rfl)] at hv
  have h : sources 0 d u F T = x := by simp [sources,x]
  simp only [Avoids,h,sub_zero,show spec d u F T = x from rfl,← hv,Protected,hc,true_and]
  constructor
  · rintro ⟨_,_,hr⟩
    obtain ⟨f,t,hp⟩ := (reducedPair_exists_iff hm x).mpr ⟨hc,dvd_refl _⟩
    have p := x.protected_iff hm rfl (f-2*t) t (by simpa using hp)
    apply ((p.mpr ?_).2)
    rw [← pairTests, sub_add_cancel, ← hp]
    exact fun h0 => hr ((x.anyLevel_iff hm rfl).mpr h0)
  · rintro ⟨hc',ha⟩
    refine ⟨fun h1 => hc' ?_,fun h2 => hc' ?_,not_exists.mpr ha⟩
    · exact .inr (.inr (.inr (.inr (.inr (.inl h1)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h2))))))

/-- For a projected single pair the shifted sources are already zero. -/
lemma projected_iff (r b t : ZMod n) :
    Avoids r (r-(b+2*t)-t) (2*t-r) {b+2*t} {t} ↔ Tests r b t := by
  have e : sources r (r-(b+2*t)-t) (2*t-r) {b+2*t} {t} = reducedPair (b+2*t) t := by
    simp [sources,spec,reducedPair]
    constructor <;> ring
  have g : (sources r (r-(b+2*t)-t) (2*t-r) {b+2*t} {t}).yukawaGCD = n := by
    rw [e]
    have dv := (reducedPair_exists_iff (dvd_refl n) (reducedPair (b+2*t) t)).mp
      ⟨b+2*t,t,by simp [ChargeSpectrum.map,reducedPair]⟩
    exact Nat.dvd_antisymm (Nat.gcd_dvd_left _ _) dv.2
  have hp : (spec (r-(b+2*t)-t) (2*t-r) {b+2*t} {t}).map
      (ZMod.castHom (dvd_refl n) (ZMod n)).toAddMonoidHom =
      projected (ZMod.castHom (dvd_refl n) (ZMod n) r) b t := by
    simp [ChargeSpectrum.map,projected,spec]
  simpa using criterion _ _ _ _ _ (dvd_refl n) g b t hp

/-- Table columns in the order (q10, q5bar, physical qHu, qHd). -/
def passes (n : ℕ) [NeZero n] (t f h d : ZMod n) : Prop :=
  Avoids 2 d (-h) {f} {t} ∧
    2 ∈ (spec d (-h) {f} {t}).ofPotentialTerm' topYukawa ∧
    2 ∈ (spec d (-h) {f} {t}).ofPotentialTerm' bottomYukawa ∧
    2 ∈ (spec d (-h) {f} {t}).ofPotentialTerm' W3

lemma passes_iff (t f h d : ZMod n) :
    passes n t f h d ↔
    Tests 2 (f-2*t) t ∧ h+t+t=2 ∧ d+f+t=2 ∧ h+h+f+f=2 := by
  have hp := projected_iff (2 : ZMod n) (f-2*t) t
  rw [sub_add_cancel] at hp
  simp only [passes]
  have hh : 2 ∈ (spec d (-h) {f} {t}).ofPotentialTerm' topYukawa ↔ h+t+t=2 := by
    simp [spec,ofPotentialTerm',eq_comm]
  have hd : 2 ∈ (spec d (-h) {f} {t}).ofPotentialTerm' bottomYukawa ↔ d+f+t=2 := by
    simp [spec,ofPotentialTerm',eq_comm]
  have hw : 2 ∈ (spec d (-h) {f} {t}).ofPotentialTerm' W3 ↔ h+h+f+f=2 := by
    simp [spec,ofPotentialTerm',eq_comm,sub_eq_add_neg]
  rw [hh,hd,hw]
  by_cases hs : h+t+t=2 ∧ d+f+t=2
  · rw [show d=2-f-t by grind,show -h=2*t-2 by grind,hp]
  · tauto

lemma tableOne :
    passes 4 1 1 0 0 ∧ passes 6 5 3 4 0 ∧ passes 8 1 5 0 4 ∧
    passes 12 5 9 4 0 ∧ passes 24 5 9 16 12 := by
  simp only [passes_iff,Tests]
  decide

lemma tableTwo : ¬ passes 3 2 0 1 0 ∧ ¬ passes 6 2 0 4 0 := by
  simp only [passes_iff,Tests]
  decide

end RSelection
