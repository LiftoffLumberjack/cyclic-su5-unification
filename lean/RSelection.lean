import Criterion

/-!
A variant with a designated superpotential charge. All field labels and
operator multisets come from Physlib. Only the neutrality test is modified.
-/
namespace RSelection
open SuperSymmetry.SU5 SuperSymmetry.SU5.ChargeSpectrum
open SuperSymmetry.SU5.PotentialTerm

variable {n m : ℕ}
def spec (d u : ZMod n) (F T : Finset (ZMod n)) : ChargeSpectrum (ZMod n) :=
  ⟨some d, some u,F,T⟩

/-- Encode the subtraction of the desired superpotential charge from each
Yukawa source. Never use this shifted spectrum for the target terms. -/
def sources (r d u : ZMod n) (F T : Finset (ZMod n)) := spec (d-r) (u+r) F T

variable (r d u : ZMod n) (F T : Finset (ZMod n))

lemma source_correct (z : ZMod n) :
    z ∈ (sources r d u F T).ofYukawaTerms ↔
    ∃ w ∈ (spec d u F T).ofYukawaTerms, z = w-r := by
  simp [sources,spec,ofYukawaTerms,ofPotentialTerm',Multiset.mem_map]
  constructor
  · rintro (⟨a,b,hab,rfl⟩ | ⟨a,b,hab,rfl⟩)
    · exact ⟨_,.inl ⟨a,b,hab,rfl⟩,by ring⟩
    · exact ⟨_,.inr ⟨a,b,hab,rfl⟩,by ring⟩
  · rintro ⟨w,(⟨a,b,hab,rfl⟩ | ⟨a,b,hab,rfl⟩),rfl⟩
    · exact .inl ⟨a,b,hab,by ring⟩
    · exact .inr ⟨a,b,hab,by ring⟩

def Avoids : Prop :=
  ¬ (spec d u F T).AllowsTerm K1 ∧ ¬ (spec d u F T).AllowsTerm K2 ∧
  ¬ ∃ z ∈ (spec d u F T).phenoConstrainingChargesSP, (sources r d u F T).Reaches (z-r)

def Weinberg : Prop :=
  ∃ z ∈ (spec d u F T).ofPotentialTerm' W3, (sources r d u F T).Reaches (z-r)

def Tests (τ b t : ZMod m) : Prop :=
  b ≠ 0 ∧ 5*t ≠ 2*τ ∧ b+5*t ≠ τ ∧ 2*b+5*t ≠ τ

/-- b=f−2t. u is the negative of the physical H_u label. -/
def projected (τ b t : ZMod m) :=
  spec (τ - (b+2*t) - t) (2*t-τ) {b+2*t} {t}

lemma projected_test (τ b t : ZMod m) :
    τ ∉ (projected τ b t).phenoConstrainingChargesSP ↔ Tests τ b t := by
  simp [projected,spec,phenoConstrainingChargesSP,ofPotentialTerm',Tests]
  grind

lemma projected_k (τ b t : ZMod m) (h : Tests τ b t) :
    ¬ (projected τ b t).AllowsTerm K1 ∧ ¬ (projected τ b t).AllowsTerm K2 := by
  simp [projected,spec,allowsTerm_iff_zero_mem_ofPotentialTerm',ofPotentialTerm']
  unfold Tests at h
  grind

lemma projected_weinberg (τ b t : ZMod m) :
    τ ∈ (projected τ b t).ofPotentialTerm' W3 ↔ 2*b + τ = 0 := by
  simp [projected,spec,ofPotentialTerm']
  grind

variable [NeZero n]
lemma projection (hm : m ∣ n) (hF : F.Nonempty) (hT : T.Nonempty)
    (hg : (sources r d u F T).yukawaGCD = m) :
    let q := (ZMod.castHom hm (ZMod m)).toAddMonoidHom
    ∃ b t, (spec d u F T).map q = projected (q r) b t := by
  have hcomplete : (sources r d u F T).IsComplete := by
    simp [sources,spec,IsComplete,hF.ne_empty,hT.ne_empty]
  obtain ⟨f,t,h⟩ := (reducedPair_exists_iff hm _).mpr ⟨hcomplete,dvd_of_eq hg.symm⟩
  refine ⟨f - 2*t,t,?_⟩
  simp [sources,spec,ChargeSpectrum.map,reducedPair,-ZMod.castHom_apply] at h
  simp [spec,ChargeSpectrum.map,projected,-ZMod.castHom_apply]
  obtain ⟨hd,hu,hs⟩ := h
  refine ⟨?_,?_,hs⟩ <;> grind

lemma criterion (hm : m ∣ n) (hg : (sources r d u F T).yukawaGCD = m)
    (b t : ZMod m)
    (hp : (spec d u F T).map (ZMod.castHom hm (ZMod m)).toAddMonoidHom =
      projected (ZMod.castHom hm (ZMod m) r) b t) :
    Avoids r d u F T ↔ Tests (ZMod.castHom hm (ZMod m) r) b t := by
  let q := (ZMod.castHom hm (ZMod m)).toAddMonoidHom
  have h : (∃ z ∈ (spec d u F T).phenoConstrainingChargesSP,
      (sources r d u F T).Reaches (z-r)) ↔
      q r ∈ ((spec d u F T).map q).phenoConstrainingChargesSP := by
    rw [← Multiset.mem_toFinset,map_phenoConstrainingChargesSP_toFinset,Finset.mem_image]
    simp only [Multiset.mem_toFinset,(sources r d u F T).reaches_iff hm hg,map_sub,sub_eq_zero]
    rfl
  rw [Avoids,h,hp]
  constructor
  · intro a; exact (projected_test _ _ _).mp a.2.2
  · intro a
    have hk := projected_k _ _ _ a
    rw [← hp] at hk
    exact ⟨fun h1 => hk.1 (map_allowsTerm h1),fun h2 => hk.2 (map_allowsTerm h2),
      (projected_test _ _ _).mpr a⟩

lemma weinberg (hm : m ∣ n) (hg : (sources r d u F T).yukawaGCD = m)
    (b t : ZMod m)
    (hp : (spec d u F T).map (ZMod.castHom hm (ZMod m)).toAddMonoidHom =
      projected (ZMod.castHom hm (ZMod m) r) b t) :
    Weinberg r d u F T ↔ 2*b+ZMod.castHom hm (ZMod m) r = 0 := by
  rw [← projected_weinberg,← hp,mem_map_ofPotentialTerm'_iff,Multiset.mem_map]
  simp only [Weinberg,(sources r d u F T).reaches_iff hm hg,map_sub,sub_eq_zero]
  rfl
end RSelection
