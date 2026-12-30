import ChargeIndex

/-!
# Cyclic reduction of complete charge spectra
The Yukawa charges vanish after reduction exactly at divisors of the index.

## i. Overview
A complete spectrum with neutral Yukawas has a single matter charge of each type.

## ii. Key results
* `reducedPair_exists_iff` identifies the images of complete spectra.

## iii. Table of contents
* A. Projection to a divisor

## iv. References
* Physlib, SuperSymmetry.SU5.ChargeSpectrum.Map and Yukawa.
-/

namespace SuperSymmetry.SU5.ChargeSpectrum
open Finset

/-!
## A. Projection to a divisor
-/

variable {m n : ℕ}

/-- Divisibility of the index tests every Yukawa term in the reduced spectrum. -/
lemma dvd_yukawaGCD_iff [NeZero n] (hm : m ∣ n) (x : ChargeSpectrum (ZMod n)) :
    m ∣ x.yukawaGCD ↔
    ∀ z ∈ (x.map (ZMod.castHom hm (ZMod m)).toAddMonoidHom).ofYukawaTerms, z = 0 := by
  rw [yukawaGCD, Nat.dvd_gcd_iff, and_iff_right hm, Finset.dvd_gcd_iff]
  have aux (z : ZMod n) : m ∣ z.val ↔ (ZMod.castHom hm (ZMod m)) z = 0 := by
    rw [← ZMod.natCast_eq_zero_iff]
    have h := map_natCast (ZMod.castHom hm (ZMod m)) z.val
    rw [ZMod.natCast_zmod_val] at h
    rw [h]
  simp only [Multiset.mem_toFinset, mem_map_ofYukawaTerms_iff, Multiset.mem_map, aux,
    RingHom.toAddMonoidHom_eq_coe]
  constructor
  · rintro h z ⟨w, hw, rfl⟩
    exact h w hw
  · exact fun h w hw => h _ ⟨w, hw, rfl⟩

lemma neutralPair_iff (x : ChargeSpectrum (ZMod m)) :
    (∃ f t, x = reducedPair f t) ↔ x.IsComplete ∧ (∀ z ∈ x.ofYukawaTerms, z = 0) := by
  constructor
  · rintro ⟨f, t, rfl⟩
    simp [IsComplete, reducedPair, ofYukawaTerms, ofPotentialTerm']
    abel
  rintro ⟨hc, hy⟩
  rcases x with ⟨(_ | d), (_ | u), F, T⟩
  all_goals simp [IsComplete] at hc
  simp [ofYukawaTerms, ofPotentialTerm', Multiset.mem_map] at hy
  obtain ⟨⟨f, hf⟩, ⟨t, ht⟩⟩ := hc
  have bot (a b) (ha : a ∈ F) (hb : b ∈ T) : d + a + b = 0 :=
    hy _ (.inr ⟨a, b, ⟨ha, hb⟩, rfl⟩)
  have top : -u + t + t = 0 := hy _ (.inl ⟨t, t, ⟨ht, ht⟩, rfl⟩)
  have hF : F = {f} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hf, fun a ha =>
    add_left_cancel (add_right_cancel ((bot a t ha ht).trans (bot f t hf ht).symm))⟩
  have hT : T = {t} := Finset.eq_singleton_iff_unique_mem.mpr ⟨ht, fun b hb =>
    add_left_cancel ((bot f b hf hb).trans (bot f t hf ht).symm)⟩
  refine ⟨f, t, ?_⟩
  have hd : d = -f - t := calc
    d = (d + f + t) - f - t := by abel
    _ = -f - t := by rw [bot f t hf ht, zero_sub]
  have hu : u = t + t := by
    rw [add_assoc] at top
    exact neg_add_eq_zero.mp top
  rw [hF, hT, hd, hu]
  rfl

/-- Reduction with a singleton pair is equivalent to completeness and index divisibility. -/
lemma reducedPair_exists_iff [NeZero n] (hm : m ∣ n) (x : ChargeSpectrum (ZMod n)) :
    (∃ f t : ZMod m, x.map (ZMod.castHom hm (ZMod m)).toAddMonoidHom = reducedPair f t) ↔
      x.IsComplete ∧ m ∣ x.yukawaGCD := by
  rw [neutralPair_iff, map_isComplete_iff, dvd_yukawaGCD_iff hm]

lemma reducedPair_inj {f t g v : ZMod m} :
    reducedPair f t = reducedPair g v ↔ f = g ∧ t = v := by
  constructor
  · intro h
    exact ⟨by simpa [reducedPair] using congrArg ChargeSpectrum.Q5 h,
      by simpa [reducedPair] using congrArg ChargeSpectrum.Q10 h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

end SuperSymmetry.SU5.ChargeSpectrum
