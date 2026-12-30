import ChargeIndex
import Mathlib.Data.Int.GCD
import Mathlib.GroupTheory.OrderOfElement
/-! Exact additive reachability under Physlib's singlet-insertion convention. -/
open SuperSymmetry.SU5
namespace SuperSymmetry.SU5.ChargeSpectrum
open PotentialTerm
variable {n m : ℕ} [NeZero n] (x : ChargeSpectrum (ZMod n))

def Reaches (a : ZMod n) : Prop := ∃ l, a ∈ x.ofYukawaTermsNSum l

omit [NeZero n] in
lemma reachesZero : x.Reaches 0 := ⟨0, by simp [ofYukawaTermsNSum]⟩

omit [NeZero n] in
lemma reachStep {a b : ZMod n} (h : x.Reaches a) (hb : b ∈ x.ofYukawaTerms) :
    x.Reaches (a+b) := by
  obtain ⟨l,hl⟩ := h
  refine ⟨l+1, ?_⟩
  rw [ofYukawaTermsNSum, Multiset.mem_add]
  exact .inr (Multiset.mem_bind.mpr ⟨a,hl,Multiset.mem_map.mpr ⟨b,hb,rfl⟩⟩)

omit [NeZero n] in
lemma reachAdd {a b : ZMod n} (ha : x.Reaches a) (hb : x.Reaches b) :
    x.Reaches (a+b) := by
  obtain ⟨l,h⟩ := hb
  induction l generalizing b with
  | zero => simp [ofYukawaTermsNSum] at h; simpa [h] using ha
  | succ l ih =>
    rw [ofYukawaTermsNSum, Multiset.mem_add] at h
    rcases h with h|h
    · exact ih h
    obtain ⟨c,hc,hb⟩ := Multiset.mem_bind.mp h
    obtain ⟨d,hd,rfl⟩ := Multiset.mem_map.mp hb
    rw [← add_assoc]
    exact x.reachStep (ih hc) hd

omit [NeZero n] in
lemma reachNsmul {a : ZMod n} (ha : x.Reaches a) (k : ℕ) : x.Reaches (k • a) := by
  induction k with
  | zero => simpa using x.reachesZero
  | succ k ih => rw [succ_nsmul]; exact x.reachAdd ih ha

def reachGroup : AddSubgroup (ZMod n) where
  carrier := {a | x.Reaches a}
  zero_mem' := x.reachesZero
  add_mem' := x.reachAdd
  neg_mem' := by
    intro a ha
    have e : (n-1) • a = -a := by
      apply eq_neg_of_add_eq_zero_left
      rw [← succ_nsmul, Nat.sub_add_cancel (NeZero.pos n), nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rw [← e]
    exact x.reachNsmul ha _

lemma gcd_mem (a b : ℕ) (ha : (a : ZMod n) ∈ x.reachGroup)
    (hb : (b : ZMod n) ∈ x.reachGroup) : (↑(Nat.gcd a b) : ZMod n) ∈ x.reachGroup := by
  have e := congrArg (fun z : ℤ => (z : ZMod n)) (Nat.gcd_eq_gcd_ab a b)
  simp only [Int.cast_natCast,Int.cast_add,Int.cast_mul] at e
  rw [e,mul_comm (a : ZMod n),mul_comm (b : ZMod n),← zsmul_eq_mul,← zsmul_eq_mul]
  exact x.reachGroup.add_mem (x.reachGroup.zsmul_mem ha _) (x.reachGroup.zsmul_mem hb _)

lemma index_mem : (x.yukawaGCD : ZMod n) ∈ x.reachGroup := by
  refine x.gcd_mem n _ (by rw [ZMod.natCast_self]; exact x.reachGroup.zero_mem) ?_
  suffices ∀ s : Finset (ZMod n), s ⊆ x.ofYukawaTerms.toFinset →
      (↑(s.gcd ZMod.val) : ZMod n) ∈ x.reachGroup from this _ (Finset.Subset.refl _)
  intro s
  induction s using Finset.induction_on with
  | empty => intro; simp
  | @insert a s h ih =>
    intro hsub
    rw [Finset.gcd_insert]
    apply x.gcd_mem
    · rw [ZMod.natCast_zmod_val]
      have ha := Multiset.mem_toFinset.mp (hsub (Finset.mem_insert_self a s))
      change x.Reaches a
      simpa using x.reachStep x.reachesZero ha
    · exact ih (Finset.Subset.trans (Finset.subset_insert _ _) hsub)

lemma reduce_zero (hm : m ∣ n) (a : ZMod n) :
    (ZMod.castHom hm (ZMod m)).toAddMonoidHom a = 0 ↔ m ∣ a.val := by
  change ZMod.castHom hm (ZMod m) a = 0 ↔ m ∣ a.val
  rw [ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.natCast_eq_zero_iff]

lemma reaches_iff (hm : m ∣ n) (hg : x.yukawaGCD = m) (a : ZMod n) :
    x.Reaches a ↔ (ZMod.castHom hm (ZMod m)).toAddMonoidHom a = 0 := by
  constructor
  · rintro ⟨l,h⟩
    induction l generalizing a with
    | zero => simp [ofYukawaTermsNSum] at h; simp [h]
    | succ l ih =>
      rw [ofYukawaTermsNSum,Multiset.mem_add] at h
      rcases h with h | h
      · exact ih a h
      obtain ⟨b,hb,h⟩ := Multiset.mem_bind.mp h
      obtain ⟨c,hc,rfl⟩ := Multiset.mem_map.mp h
      rw [map_add,ih b hb,zero_add,reduce_zero,← hg]
      exact dvd_trans (Nat.gcd_dvd_right _ _) (Finset.gcd_dvd (Multiset.mem_toFinset.mpr hc))
  · rw [reduce_zero, ← hg]
    rintro ⟨k,hk⟩
    have H := x.reachGroup.nsmul_mem x.index_mem k
    rw [nsmul_eq_mul,mul_comm,← Nat.cast_mul,← hk,ZMod.natCast_zmod_val] at H
    exact H

lemma anyLevel_iff (hm : m ∣ n) (hg : x.yukawaGCD = m) :
    (∃ l, x.YukawaGeneratesDangerousAtLevel l) ↔
      0 ∈ (x.map (ZMod.castHom hm (ZMod m)).toAddMonoidHom).phenoConstrainingChargesSP := by
  rw [← Multiset.mem_toFinset, map_phenoConstrainingChargesSP_toFinset, Finset.mem_image]
  simp only [yukawaGeneratesDangerousAtLevel_iff_toFinset, Finset.ne_empty_iff_nonempty,
    Finset.Nonempty, Finset.mem_inter, Multiset.mem_toFinset, ← x.reaches_iff hm hg, Reaches]
  grind

lemma term_iff (hm : m ∣ n) (hg : x.yukawaGCD = m) (T : PotentialTerm) :
    (∃ a ∈ x.ofPotentialTerm' T, x.Reaches a) ↔
      (x.map (ZMod.castHom hm (ZMod m)).toAddMonoidHom).AllowsTerm T := by
  rw [allowsTerm_iff_zero_mem_ofPotentialTerm',mem_map_ofPotentialTerm'_iff,Multiset.mem_map]
  simp only [x.reaches_iff hm hg]

end SuperSymmetry.SU5.ChargeSpectrum
