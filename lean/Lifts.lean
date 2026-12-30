import Reduction
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Counting lifts of the cyclic Yukawa reduction
We count all complete spectra above one reduced pair with prescribed exact index.

## i. Overview
The fiber of a single matter label consists of all nonempty subsets of an ordinary
residue fiber. Independence of the four fields gives a block count. At each refinement
of the modulus, these blocks are disjoint. Divisor inversion then isolates the exact index.

## ii. Key results
* `card_liftBlock` counts arbitrary lifts.
* `card_exactLifts` counts those with a prescribed exact index.

## iii. Table of contents
* A. Fibers of single charges
* B. Spectra over one reduced pair
* C. Inversion on divisors

## iv. References
* Physlib, SuperSymmetry.SU5.ChargeSpectrum.Map.
* Mathlib, NumberTheory.ArithmeticFunction.Moebius.
-/

namespace SuperSymmetry.SU5.ChargeSpectrum
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

variable {n m q : ℕ}

/-!
## A. Fibers of single charges
-/

/-- Residue map for a divisor of the original order. -/
def reduceCharge (hm : m ∣ n) : ZMod n →+ ZMod m :=
  (ZMod.castHom hm (ZMod m)).toAddMonoidHom

lemma residueFiber_card [NeZero n] [NeZero m] (hm : m ∣ n) (a : ZMod m) :
    #{z : ZMod n | reduceCharge hm z = a} = n / m := by
  let r := reduceCharge hm
  have eq (b : ZMod m) : #{z : ZMod n | r z = b} = #{z : ZMod n | r z = a} := by
    obtain ⟨v, hv⟩ := (show Function.Surjective r from ZMod.castHom_surjective hm) (a - b)
    refine Finset.card_bij (fun z _ => z + v) ?_ ?_ ?_
    · intro z hz
      simp only [mem_filter, mem_univ, true_and] at *
      rw [map_add, hz, hv]
      abel
    · exact fun _ _ _ _ h => add_right_cancel h
    · intro z hz
      refine ⟨z - v, ?_, sub_add_cancel _ _⟩
      simp only [mem_filter, mem_univ, true_and] at *
      rw [map_sub, hz, hv]
      abel
  apply Nat.eq_div_of_mul_eq_right (NeZero.ne m)
  have h := Finset.sum_card_fiberwise_eq_card_filter univ univ r
  rw [sum_congr rfl (fun b _ => eq b)] at h
  simpa [ZMod.card, r] using h

lemma higgsFiber_card [NeZero n] [NeZero m] (hm : m ∣ n) (a : ZMod m) :
    #(((univ : Finset (ZMod n)).map ⟨Option.some, Option.some_injective _⟩ ∪
      {none}).filter (fun z => reduceCharge hm <$> z = some a)) = n / m := by
  rw [← residueFiber_card hm a]
  symm
  refine Finset.card_bij (fun z _ => some z) ?_ ?_ ?_
  · intro z hz
    simp at hz
    simp [hz]
  · exact fun _ _ _ _ h => Option.some.inj h
  · rintro (_ | z) hz
    · simp at hz
    · exact ⟨z, by simpa using hz, rfl⟩

lemma matterFiber_card [NeZero n] [NeZero m] (hm : m ∣ n) (a : ZMod m) :
    #(((univ : Finset (ZMod n)).filter (fun z => reduceCharge hm z ∈ ({a} : Finset _))).powerset.filter
      (fun s => s.image (reduceCharge hm) = {a})) = 2 ^ (n / m) - 1 := by
  simp only [mem_singleton]
  let P := (univ : Finset (ZMod n)).filter (fun z => reduceCharge hm z = a)
  have eq : P.powerset.filter (fun s => s.image (reduceCharge hm) = {a}) =
      P.powerset.erase ∅ := by
    ext S
    simp only [mem_filter, mem_powerset, mem_erase]
    constructor
    · rintro ⟨hS, hi⟩
      refine ⟨?_, hS⟩
      rintro rfl
      simp at hi
      exact (singleton_nonempty a).ne_empty hi.symm
    · rintro ⟨hne, hs⟩
      obtain ⟨z, hz⟩ := Finset.ne_empty_iff_nonempty.mp hne
      refine ⟨hs, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
      · exact mem_image.mpr ⟨z, hz, (mem_filter.mp (hs hz)).2⟩
      · intro w hw
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
        exact (mem_filter.mp (hs hv)).2
  rw [eq, card_erase_of_mem (by simp), card_powerset]
  rw [show #P = n / m from residueFiber_card hm a]

/-!
## B. Spectra over one reduced pair
-/

/-- All complete spectra over a fixed reduced pair, including those with larger index. -/
def liftBlock [NeZero n] (hm : m ∣ n) (f t : ZMod m) : Finset (ChargeSpectrum (ZMod n)) :=
  preimageOfFinset univ univ (reduceCharge hm) (reducedPair f t)

lemma mem_liftBlock [NeZero n] (hm : m ∣ n) (f t : ZMod m) (x : ChargeSpectrum (ZMod n)) :
    x ∈ liftBlock hm f t ↔ x.map (reduceCharge hm) = reducedPair f t := by
  rw [liftBlock, ← Finset.mem_coe, preimageOfFinset_eq, Set.mem_ofPred_eq]
  exact and_iff_left (ofFinset_univ _)

/-- Both Higgs labels lift independently, and both matter sets are arbitrary nonempty
subsets of the corresponding fibers. -/
lemma card_liftBlock [NeZero n] [NeZero m] (hm : m ∣ n) (f t : ZMod m) :
    #(liftBlock hm f t) = (n / m) ^ 2 * (2 ^ (n / m) - 1) ^ 2 := by
  rw [liftBlock, ← preimageOfFinset_card_eq]
  unfold preimageOfFinsetCard
  dsimp only [reducedPair]
  erw [higgsFiber_card, higgsFiber_card, matterFiber_card, matterFiber_card]
  ring

lemma reduceCharge_comp (ha : m ∣ q) (hb : q ∣ n) :
    (reduceCharge ha).comp (reduceCharge hb) = reduceCharge (ha.trans hb) := by
  exact congrArg RingHom.toAddMonoidHom (ZMod.castHom_comp ha hb)

lemma map_reducedPair (ha : m ∣ q) (f t : ZMod q) :
    (reducedPair f t).map (reduceCharge ha) = reducedPair (reduceCharge ha f)
      (reduceCharge ha t) := by
  simp [reducedPair, ChargeSpectrum.map]

/-- Distinct projected matter pairs index disjoint blocks. -/
lemma pair_disjoint [NeZero n] (hm : m ∣ n) (s : Finset (ZMod m × ZMod m)) :
    (s : Set (ZMod m × ZMod m)).PairwiseDisjoint fun ft => liftBlock hm ft.1 ft.2 := by
  intro a _ b _ h
  refine Finset.disjoint_left.mpr ?_
  intro x hx hy
  have e := ((mem_liftBlock hm a.1 a.2 x).mp hx).symm.trans ((mem_liftBlock hm b.1 b.2 x).mp hy)
  exact h (Prod.ext (reducedPair_inj.mp e).1 (reducedPair_inj.mp e).2)

/-- Refining the modulus from m to q partitions the lifts of index divisible by q. -/
lemma refine_liftBlock [NeZero n] [NeZero q] (ha : m ∣ q) (hb : q ∣ n) (f t : ZMod m) :
    (liftBlock (ha.trans hb) f t).filter (fun x => q ∣ x.yukawaGCD) =
    (({z : ZMod q | reduceCharge ha z = f} : Finset (ZMod q)) ×ˢ
      ({z : ZMod q | reduceCharge ha z = t} : Finset (ZMod q))).biUnion
        (fun p => liftBlock hb p.1 p.2) := by
  ext x
  simp only [mem_filter, mem_liftBlock, mem_biUnion, mem_product, mem_univ, true_and]
  rw [← reduceCharge_comp ha hb, ← map_map]
  constructor
  · rintro ⟨e, hdvd⟩
    have hc : x.IsComplete := by
      rw [← map_isComplete_iff (f := reduceCharge hb),
        ← map_isComplete_iff (f := reduceCharge ha), e]
      simp [IsComplete, reducedPair]
    obtain ⟨g, v, hg⟩ := (reducedPair_exists_iff hb x).mpr ⟨hc, hdvd⟩
    change x.map (reduceCharge hb) = reducedPair g v at hg
    rw [hg, map_reducedPair] at e
    exact ⟨(g,v), reducedPair_inj.mp e, hg⟩
  · rintro ⟨⟨g, v⟩, ⟨hg, hv⟩, e⟩
    refine ⟨?_, ((reducedPair_exists_iff hb x).mp ⟨g, v, e⟩).2⟩
    dsimp only at hg hv e
    rw [e, map_reducedPair, hg, hv]

lemma refined_lifts_card [NeZero n] [NeZero m] [NeZero q] (ha : m ∣ q) (hb : q ∣ n)
    (f t : ZMod m) :
    #((liftBlock (ha.trans hb) f t).filter (fun x => q ∣ x.yukawaGCD)) =
      (q / m)^2 * ((n / q)^2 * (2^(n/q) - 1)^2) := by
  rw [refine_liftBlock ha hb, card_biUnion (pair_disjoint hb _)]
  simp only [card_liftBlock, sum_const, smul_eq_mul, card_product, residueFiber_card]
  ring

/-!
## C. Inversion on divisors
-/

lemma moebius_divisor_filter {h s : ℕ} (hh : h ≠ 0) (hs : s ∣ h) :
    (∑ j ∈ h.divisors, if j ∣ s then μ j else 0) = if s = 1 then 1 else 0 := by
  have H : h.divisors.filter (fun j => j ∣ s) = s.divisors := by
    ext j
    rw [mem_filter, Nat.mem_divisors, Nat.mem_divisors]
    exact ⟨fun a => ⟨a.2, ne_zero_of_dvd_ne_zero hh hs⟩,
      fun a => ⟨⟨a.1.trans hs, hh⟩, a.1⟩⟩
  rw [← Finset.sum_filter, H, ← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]

lemma moebius_card_filter {α : Type} {h : ℕ} (hh : h ≠ 0) (X : Finset α) (r : α → ℕ)
    (hr : ∀ x ∈ X, r x ∣ h) :
    (#(X.filter (fun x => r x = 1)) : ℤ) =
      ∑ j ∈ h.divisors, μ j * (#(X.filter fun x => j ∣ r x) : ℤ) := by
  simp_rw [← sum_boole, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm (s := h.divisors)]
  refine sum_congr rfl ?_
  intro x hx
  exact (moebius_divisor_filter hh (hr x hx)).symm

/-- The spectra over one pair with exact Yukawa index m. -/
def exactLifts [NeZero n] (hm : m ∣ n) (f t : ZMod m) : Finset (ChargeSpectrum (ZMod n)) :=
  (liftBlock hm f t).filter (fun x => x.yukawaGCD = m)

/-- The lift factor in the all-orders formula. -/
def liftFactor (h : ℕ) : ℤ :=
  (h : ℤ)^2 * ∑ j ∈ h.divisors, μ j * ((2 : ℤ)^(h/j)-1)^2

lemma liftBlock_index [NeZero n] {hm : m ∣ n} {f t : ZMod m} {x : ChargeSpectrum (ZMod n)}
    (hx : x ∈ liftBlock hm f t) : m ∣ x.yukawaGCD :=
  ((reducedPair_exists_iff hm x).mp ⟨f, t, (mem_liftBlock hm f t x).mp hx⟩).2

lemma indexRatio [NeZero n] {hm : m ∣ n} {f t : ZMod m} {x : ChargeSpectrum (ZMod n)}
    (hx : x ∈ liftBlock hm f t) : x.yukawaGCD / m ∣ n / m := by
  apply (Nat.dvd_div_iff_mul_dvd hm).mpr
  rw [Nat.mul_div_cancel' (liftBlock_index hx)]
  exact Nat.gcd_dvd_left _ _

lemma lift_card_sum [NeZero n] [NeZero m] (hm : m ∣ n) (f t : ZMod m)
    (X : Finset (ChargeSpectrum (ZMod n))) (hX : X ⊆ liftBlock hm f t) :
    (#(X.filter (fun x => x.yukawaGCD = m)) : ℤ) =
      ∑ j ∈ (n/m).divisors, μ j * (#(X.filter fun x => m*j ∣ x.yukawaGCD) : ℤ) := by
  have hpos : n / m ≠ 0 := ne_zero_of_dvd_ne_zero (NeZero.ne n) (Nat.div_dvd_of_dvd hm)
  have h₀ : X.filter (fun x => x.yukawaGCD = m) =
      X.filter (fun x => x.yukawaGCD / m = 1) := by
    apply filter_congr
    intro x hx
    rw [Nat.div_eq_iff_eq_mul_left (NeZero.pos m) (liftBlock_index (hX hx)), one_mul]
  rw [h₀, moebius_card_filter hpos X _ (fun x hx => indexRatio (hX hx))]
  apply sum_congr rfl
  intro j _
  have he : X.filter (fun x => j ∣ x.yukawaGCD / m) =
      X.filter (fun x => m*j ∣ x.yukawaGCD) :=
    filter_congr fun _ hx => Nat.dvd_div_iff_mul_dvd (liftBlock_index (hX hx))
  rw [he]

lemma refined_lifts_card_int [NeZero n] [NeZero m] (hm : m ∣ n) (f t : ZMod m)
    {j : ℕ} (hj : j ∈ (n/m).divisors) :
    (#((liftBlock hm f t).filter fun x => m*j ∣ x.yukawaGCD) : ℤ) =
      ((n/m : ℕ) : ℤ)^2 * ((2 : ℤ)^(n/m/j) - 1)^2 := by
  have hdvd := Nat.dvd_of_mem_divisors hj
  have hd := (Nat.dvd_div_iff_mul_dvd hm).mp hdvd
  let : NeZero (m * j) := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) hd⟩
  rw [refined_lifts_card (dvd_mul_right m j) hd f t,
    Nat.mul_div_cancel_left j (NeZero.pos m), ← Nat.div_div_eq_div_mul]
  have he : ((j : ℤ) * ((n/m/j : ℕ) : ℤ)) = ((n/m : ℕ) : ℤ) := by
    exact_mod_cast Nat.mul_div_cancel' hdvd
  rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_pow, Int.natCast_pow, Int.natCast_pow,
    Int.natCast_sub (Nat.one_le_pow _ _ (by decide)), Int.natCast_pow]
  simp only [Nat.cast_ofNat, Int.natCast_one]
  conv_rhs => rw [← he]
  ring

/-- Exact lifts of any fixed reduced pair, with every choice of nonempty matter sets. -/
lemma card_exactLifts [NeZero n] [NeZero m] (hm : m ∣ n) (f t : ZMod m) :
    (#(exactLifts hm f t) : ℤ) = liftFactor (n/m) := by
  rw [exactLifts, lift_card_sum hm f t _ (Finset.Subset.refl _),
    liftFactor, Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [refined_lifts_card_int hm f t hj]
  ring

end SuperSymmetry.SU5.ChargeSpectrum
