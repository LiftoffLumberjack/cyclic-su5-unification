import Flux
import Mathlib.Tactic.LinearCombination

/-!
# Counting direct Weinberg terms in the lifts of a reduced spectrum

Count the cyclic spectra in which W3 is neutral with no singlet insertions.

## i. Overview

A pair of F labels is directly neutral when they are reflections in the up-Higgs label.
The reflection on one residue fiber has at most one fixed point. The subsets that avoid
all neutral pairs therefore have three choices per two-element orbit.

## ii. Key results

* `reflection_count` counts subsets avoiding a reflected pair.
* `directBlock_card` counts direct lifts of one quotient spectrum.

## iii. Table of contents

* A. Counting subsets by reflection
* B. Counting direct lifts
* C. Refining the modulus

## iv. References

Cyclic charges beyond four insertions, working note, 30 December 2026, page 5.
-/

namespace SuperSymmetry.SU5.ChargeSpectrum

open Finset PotentialTerm

/-! ## A. Counting subsets by reflection -/

section Reflection

variable {α : Type} [DecidableEq α] (g : α → α)

/-- Subsets containing no pair consisting of a point and its reflection, including
the case where the point is its own reflection. -/
def avoiding (s : Finset α) : Finset (Finset α) :=
  s.powerset.filter (fun S => ∀ x ∈ S, g x ∉ S)

private lemma mem_avoiding {s S : Finset α} :
    S ∈ avoiding g s ↔ S ⊆ s ∧ ∀ x ∈ S, g x ∉ S := by
  simp only [avoiding, mem_filter, mem_powerset]

private lemma avoid_with (hg : Function.Involutive g) (s : Finset α)
    (x : α) (hx : x ∈ s) (hn : g x ≠ x) :
    #((avoiding g s).filter (fun S => x ∈ S)) =
      #(avoiding g ((s.erase x).erase (g x))) := by
  symm
  refine card_bij (fun S _ => insert x S) ?_ ?_ ?_
  · intro S hS
    obtain ⟨sub,ok⟩ := (mem_avoiding g).mp hS
    simp only [mem_filter, mem_avoiding, insert_subset_iff, mem_insert,
      true_or, and_true]
    have hgx : g x ∉ S := fun h => (mem_erase.mp (sub h)).1 rfl
    refine ⟨⟨hx, sub.trans ((erase_subset _ _).trans (erase_subset _ _))⟩,
      ?_⟩
    rintro z (rfl | hz)
    · exact not_or.mpr ⟨hn, hgx⟩
    refine not_or.mpr ⟨?_, ok z hz⟩
    intro he
    exact hgx (by rwa [← he,hg z])
  · intro S hS T hT he
    have miss {U} (hU : U ∈ avoiding g ((s.erase x).erase (g x))) : x ∉ U :=
      fun h => (mem_erase.mp (mem_erase.mp (((mem_avoiding g).mp hU).1 h)).2).1 rfl
    simpa [Finset.erase_insert (miss hS), Finset.erase_insert (miss hT)] using
      congrArg (fun V : Finset α => V.erase x) he
  · intro S h
    obtain ⟨⟨sub,ok⟩, hS⟩ := (show (S ⊆ s ∧ ∀ z ∈ S, g z ∉ S) ∧ x ∈ S from
      by simpa only [mem_filter, mem_avoiding] using h)
    refine ⟨S.erase x, (mem_avoiding g).mpr ⟨?_, ?_⟩, insert_erase hS⟩
    · intro z hz
      obtain ⟨hne, hin⟩ := mem_erase.mp hz
      refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨hne,sub hin⟩⟩
      exact fun e => ok x hS (e ▸ hin)
    · exact fun z hz hgz => ok z (mem_erase.mp hz).2 (mem_erase.mp hgz).2

private lemma avoid_without (s : Finset α) (x : α) :
    (avoiding g s).filter (fun S => x ∉ S) = avoiding g (s.erase x) := by
  ext S
  simp only [mem_filter, mem_avoiding, subset_iff, mem_erase]
  grind

private lemma avoid_split (hg : Function.Involutive g) (s : Finset α)
    (x : α) (hx : x ∈ s) (hn : g x ≠ x) :
    #(avoiding g s) =
      #(avoiding g ((s.erase x).erase (g x))) + #(avoiding g (s.erase x)) := by
  rw [← card_filter_add_card_filter_not (s := avoiding g s) (fun S => x ∈ S),
    avoid_with g hg s x hx hn, avoid_without]

/-- Three choices per nontrivial orbit. A possible lone fixed point must be absent. -/
lemma reflection_count (hg : Function.Involutive g) (s : Finset α)
    (stable : ∀ x ∈ s, g x ∈ s)
    (uniq : ∀ x ∈ s, ∀ y ∈ s, g x = x → g y = y → x = y) :
    #(avoiding g s) = 3^(s.card / 2) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hf : ∀ x ∈ s, g x = x
    · have small : s.card ≤ 1 := card_le_one.mpr fun x hx y hy => uniq x hx y hy (hf x hx) (hf y hy)
      have he : avoiding g s = {∅} := by
        ext S
        simp only [mem_avoiding, mem_singleton]
        constructor
        · rintro ⟨hs,h⟩
          exact eq_empty_of_forall_notMem fun x hx => h x hx (by rwa [hf x (hs hx)])
        · rintro rfl
          simp
      rw [he, card_singleton, show s.card/2 = 0 by omega, pow_zero]
    push Not at hf
    obtain ⟨x,hx,hn⟩ := hf
    have hy := mem_erase.mpr ⟨hn,stable x hx⟩
    have hr : (s.erase x).erase (g x) ⊂ s :=
      Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hx)
    have hs : ∀ z ∈ (s.erase x).erase (g x), g z ∈ (s.erase x).erase (g x) := by
      intro z hz
      simp only [mem_erase] at hz ⊢
      exact ⟨fun h => hz.2.1 (hg.injective h),
        fun h => hz.1 (by rw [← h,hg z]), stable z hz.2.2⟩
    have hi := ih _ hr hs fun z hz w hw => uniq z (hr.1 hz) w (hr.1 hw)
    have hc : s.card/2 = ((s.erase x).erase (g x)).card / 2 + 1 := by
      have ht := card_pos.mpr ⟨_,hy⟩
      rw [card_erase_of_mem hy]
      rw [card_erase_of_mem hx] at ht ⊢
      omega
    rw [avoid_split g hg s x hx hn, avoid_split g hg _ _ hy (by rw [hg x]; exact hn.symm),
      hg x, erase_right_comm (s := s.erase x) (a := g x) (b := x), erase_idem, hi, hc, pow_succ]
    ring

end Reflection

/-! ## B. Counting direct lifts -/
variable {n m q : ℕ} [NeZero n] [NeZero m]

omit [NeZero n] in
private lemma w3_repr (d : Option (ZMod n)) (u : ZMod n) (F T : Finset (ZMod n)) :
    (ChargeSpectrum.mk d (some u) F T).AllowsTerm W3 ↔ ∃ z ∈ F, u+u-z ∈ F := by
  simp [allowsTerm_iff_zero_mem_ofPotentialTerm', ofPotentialTerm']
  grind

omit [NeZero n] [NeZero m] in
private lemma fixed_unique (hm : m ∣ n) (f : ZMod m) (u z : ZMod n)
    (hz : reduceCharge hm z = f) (hne : f ≠ reduceCharge hm u) (e : u+u-z = z) :
    2 * (z-u).val = n := by
  have h : -(z-u) = z-u := by linear_combination e
  refine ((ZMod.neg_eq_self_iff _).mp h).resolve_left ?_
  exact fun bad => hne (hz.symm.trans (congrArg _ (sub_eq_zero.mp bad)))

private lemma direct_fiber (hm : m ∣ n) (f : ZMod m) (u : ZMod n)
    (hne : f ≠ reduceCharge hm u) (h : 2*(f - reduceCharge hm u) = 0) :
    #((((univ : Finset (ZMod n)).filter (fun z => reduceCharge hm z ∈ ({f} : Finset _))).powerset.filter
      (fun S => S.image (reduceCharge hm) = {f})).filter
      (fun S => ∃ z ∈ S, u+u-z ∈ S)) = 2^(n/m) - 3^(n/m/2) := by
  let K : Finset (ZMod n) := {z : ZMod n | reduceCharge hm z = f}
  let g := fun z => u+u-z
  have inv : Function.Involutive g := fun z => sub_sub_cancel _ _
  have stable : ∀ x ∈ K, g x ∈ K := by
    intro z hz
    simp [g, K] at hz ⊢
    rw [hz]
    linear_combination -h
  have uniq : ∀ x ∈ K, ∀ y ∈ K, g x = x → g y = y → x = y := by
    intro x hx y hy ex ey
    have a := fixed_unique hm f u x (mem_filter.mp hx).2 hne ex
    have b := fixed_unique hm f u y (mem_filter.mp hy).2 hne ey
    exact sub_left_inj.mp ((ZMod.val_injective n) (Nat.eq_of_mul_eq_mul_left
      (by decide : 0 < 2) (a.trans b.symm)))
  simp only [mem_singleton]
  have eq : (K.powerset.filter (fun S => S.image (reduceCharge hm) = {f})).filter
      (fun S => ∃ z ∈ S, u+u-z ∈ S) =
      K.powerset.filter (fun S => ¬ ∀ z ∈ S, g z ∉ S) := by
    ext S
    simp only [mem_filter, mem_powerset, g]
    push Not
    constructor
    · rintro ⟨⟨hs,_⟩,hp⟩
      exact ⟨hs,hp⟩
    · rintro ⟨hs,a⟩
      refine ⟨⟨hs,eq_singleton_iff_unique_mem.mpr ⟨?_,?_⟩⟩,a⟩
      · obtain ⟨z,hz,_⟩ := a
        exact mem_image.mpr ⟨z,hz,(mem_filter.mp (hs hz)).2⟩
      · intro y hy
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
        exact (mem_filter.mp (hs hz)).2
  rw [eq]
  have he : (K.powerset.filter (fun S => ¬ ∀ z ∈ S, g z ∉ S)) =
      K.powerset \ avoiding g K := by
    ext S
    simp only [mem_filter, mem_sdiff, avoiding]
    exact ⟨fun h => ⟨h.1,fun hn => h.2 hn.2⟩, fun h => ⟨h.1, fun hn => h.2 ⟨h.1, hn⟩⟩⟩
  have sub : avoiding g K ⊆ K.powerset := fun _ hs => mem_powerset.mpr ((mem_avoiding g).mp hs).1
  rw [he, card_sdiff_of_subset sub, reflection_count g inv K stable uniq,
    card_powerset, show K.card = n/m from residueFiber_card hm f]

/-- Direct lifts inside a single full block, before testing exact index. -/
def directBlock (hm : m ∣ n) (f t : ZMod m) : Finset (ChargeSpectrum (ZMod n)) :=
  (liftBlock hm f t).filter (fun x => x.AllowsTerm W3)

omit [NeZero n] in
private lemma direct_count_product
    (D U : Finset (Option (ZMod n))) (F T : Finset (Finset (ZMod n))) (c : ℕ)
    (h : ∀ u ∈ U, ∃ v, u = some v ∧ #(F.filter (fun S => ∃ z ∈ S, v+v-z ∈ S)) = c) :
    #((((D.product (U.product (F.product T))).map toProd.symm.toEmbedding) :
        Finset (ChargeSpectrum (ZMod n))).filter (fun x => x.AllowsTerm W3)) =
      D.card * (U.card * (c * T.card)) := by
  simp only [Finset.product_eq_sprod]
  rw [filter_map, card_map, card_filter, sum_product]
  trans ∑ _ ∈ D, U.card * (c * T.card)
  · refine sum_congr rfl ?_
    intro d _
    rw [sum_product]
    trans ∑ _ ∈ U, c * T.card
    · refine sum_congr rfl ?_
      intro u hu
      obtain ⟨v,rfl,hv⟩ := h u hu
      rw [sum_product, ← hv, card_filter, Finset.sum_mul]
      refine sum_congr rfl ?_
      intro S _
      by_cases good : ∃ z ∈ S, v+v-z ∈ S <;>
        simp [Function.comp, toProd, w3_repr, good]
    · simp [sum_const]
  · simp [sum_const]

lemma directBlock_card (hm : m ∣ n) (f t : ZMod m) (hne : f ≠ t+t)
    (h : 2*(f-(t+t)) = 0) :
    #(directBlock hm f t) = (n/m)^2 * (2^(n/m)-1) * (2^(n/m)-3^(n/m/2)) := by
  rw [directBlock, liftBlock, preimageOfFinset]
  dsimp only [reducedPair]
  rw [direct_count_product _ _ _ _ (2^(n/m)-3^(n/m/2))]
  · erw [higgsFiber_card,higgsFiber_card,matterFiber_card]
    ring
  · rintro (_|u) hu
    · simp at hu
    · refine ⟨u,rfl, direct_fiber hm f u ?_ ?_⟩ <;> simp at hu <;> simp [hu,hne,h]

/-! ## C. Refining the modulus -/

omit [NeZero m] in
private lemma directBlock_zero (hm : m ∣ n) (f t : ZMod m) (h : 2*(f-(t+t)) ≠ 0) :
    #(directBlock hm f t) = 0 := by
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨hx, hw⟩ := mem_filter.mp hx
  have hq := map_allowsTerm (f := reduceCharge hm) hw
  rw [(mem_liftBlock hm f t x).mp hx] at hq
  apply h
  simpa [two_mul] using (pairW (f-(t+t)) t).mp (by simpa [two_mul] using hq)

/-- At modulus q only the lifts whose matter difference still has order two contribute. -/
lemma refined_direct_count [NeZero q] (ha : m ∣ q) (hb : q ∣ n)
    (f t : ZMod m) (hne : f ≠ t+t) (h : 2*(f-(t+t)) = 0) :
    #((directBlock (ha.trans hb) f t).filter (fun x => q ∣ x.yukawaGCD)) =
      (if 2 ∣ q/m then 0 else q/m) * ((n/q)^2 * (2^(n/q)-1) * (2^(n/q)-3^(n/q/2))) := by
  let P : Finset (ZMod q × ZMod q) :=
    ({z : ZMod q | reduceCharge ha z = f} : Finset (ZMod q)) ×ˢ
      ({z : ZMod q | reduceCharge ha z = t} : Finset (ZMod q))
  have hd : (P : Set (ZMod q × ZMod q)).PairwiseDisjoint (fun p => directBlock hb p.1 p.2) := by
    intro a ha' b hb' hne'
    exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) (pair_disjoint hb P ha' hb' hne')
  rw [directBlock, filter_comm, refine_liftBlock ha hb, filter_biUnion]
  change #(P.biUnion (fun p => directBlock hb p.1 p.2)) = _
  rw [card_biUnion hd, ← pair_lifts_W3 ha f t hne h, card_filter, Finset.sum_mul]
  apply sum_congr rfl
  rintro ⟨F,T⟩ hp
  simp only [P, mem_product, mem_filter, mem_univ, true_and] at hp
  have hm : F ≠ T+T := by
    intro e
    exact hne (by rw [← hp.1,e,map_add,hp.2])
  split_ifs with ht
  · rw [one_mul]
    exact directBlock_card hb F T hm ht
  · rw [zero_mul]
    exact directBlock_zero hb F T ht

private lemma pow_le_pow_half (k : ℕ) : 3^(k/2) ≤ 2^k := by
  calc
    _ ≤ (2^2)^(k/2) := Nat.pow_le_pow_left (by decide) _
    _ = 2^(2*(k/2)) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- The factor for lifts in which the Weinberg term needs no insertions. -/
def directFactor (h : ℕ) : ℤ :=
  ∑ j ∈ h.divisors, if 2 ∣ j then 0 else
    ArithmeticFunction.moebius j * j * ((h/j : ℕ) : ℤ)^2 * (2^(h/j)-1) * (2^(h/j)-3^(h/j/2))

/-- Exact lifts of a surviving pair that already have a neutral Weinberg term. -/
lemma card_exactDirectLifts (hm : m ∣ n) (f t : ZMod m) (hne : f ≠ t+t)
    (h : 2*(f-(t+t)) = 0) :
    (#((exactLifts hm f t).filter (fun x => x.AllowsTerm W3)) : ℤ) = directFactor (n/m) := by
  rw [exactLifts, filter_comm]
  change (#((directBlock hm f t).filter (fun x => x.yukawaGCD = m)) : ℤ) = _
  rw [lift_card_sum hm f t _ (show directBlock hm f t ⊆ liftBlock hm f t from filter_subset _ _),
    directFactor]
  apply sum_congr rfl
  intro j hj
  have hd := (Nat.dvd_div_iff_mul_dvd hm).mp (Nat.dvd_of_mem_divisors hj)
  let : NeZero (m*j) := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) hd⟩
  rw [refined_direct_count (dvd_mul_right m j) hd f t hne h,
    Nat.mul_div_cancel_left j (NeZero.pos m), ← Nat.div_div_eq_div_mul]
  split_ifs
  · simp
  · simp only [Int.natCast_mul, Int.natCast_sub (pow_le_pow_half _),
      Int.natCast_sub (Nat.one_le_pow _ _ (by decide : 0 < (2 : ℕ))), Int.natCast_pow, Nat.cast_ofNat,
      Int.natCast_one]
    ring

end SuperSymmetry.SU5.ChargeSpectrum
