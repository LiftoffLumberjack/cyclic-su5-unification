import DirectTotal

/-!
# Strict inclusion among exact lifts

## i. Overview

The two factors depend only on the fiber size h. Evaluate them on an auxiliary
quotient of order two with matter labels 1 and 0. This pair tests the factors
only and need not meet the phenomenological constraints. The ten labels 0 and 2
force exact index two. The five-bar labels 1 and −1 witness a neutral pair.
Removing −1 leaves no neutral pair when h > 1.

## ii. Key results

* `positive_directFactor` gives a direct lift for every positive fiber size.
* `lt_liftFactor` proves a strict difference for every nontrivial fiber.
* `strict_gap_iff` detects a strict difference using a proper divisor of the cyclic order.
* `direct_nonempty` and `reachable_nonempty` give the common existence condition.

## iii. Table of contents

* A. Witnesses for the two factors
* B. A criterion for a strict difference in the totals
* C. Existence at each cyclic order

## iv. References

Cyclic charges beyond four insertions, working note, 30 December 2026, page 5.
-/

namespace SuperSymmetry.SU5.ChargeSpectrum
open Finset PotentialTerm
variable {n : ℕ} [NeZero n]

/-! ## A. Witnesses for the two factors -/

private def twoWitness (F : Finset (ZMod n)) : ChargeSpectrum (ZMod n) :=
  ⟨some (-1),some 0,F,{0,2}⟩

private lemma twoWitness_mem (he : 2 ∣ n) (F : Finset (ZMod n))
    (hF : F.image (reduceCharge he) = {1}) :
    twoWitness F ∈ exactLifts he 1 0 := by
  have red : twoWitness F ∈ liftBlock he 1 0 := by
    rw [mem_liftBlock]
    have h1 : reduceCharge he 1 = 1 := (ZMod.castHom he (ZMod 2)).map_one
    have h2 : reduceCharge he 2 = 0 := by
      rw [show (2 : ZMod n) = 1+1 by ring,map_add,h1]
      decide
    simp [twoWitness, map, reducedPair,hF,h1,h2]
  rw [exactLifts, mem_filter]
  refine ⟨red, Nat.dvd_antisymm ?_ (liftBlock_index red)⟩
  let q := (twoWitness F).yukawaGCD
  have hq : q ∣ n := gcd_dvd_size _
  have top := (dvd_yukawaGCD_iff hq _).mp (dvd_refl q)
  have eq : (2 : ZMod q) = 0 := by
    apply top
    simp [twoWitness, map, ofYukawaTerms, ofPotentialTerm']
    have hv : ((2 : ZMod n).cast : ZMod q) = 2 := by
      change ZMod.castHom hq (ZMod q) 2 = 2
      simp only [map_ofNat]
    exact Or.inl ⟨0,2,by simp [hv]⟩
  exact (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using eq)

/-- The two opposite labels in the auxiliary fiber guarantee direct neutrality. -/
lemma positive_directFactor (h : ℕ) [NeZero h] : 0 < directFactor h := by
  have he : 2 ∣ 2*h := dvd_mul_right _ _
  have e := card_exactDirectLifts he 1 0 (by decide) (by decide)
  rw [Nat.mul_div_cancel_left _ (by decide)] at e
  rw [← e]
  have hc : 0 < #((exactLifts he 1 0).filter (fun x => x.AllowsTerm W3)) := by
    refine card_pos.mpr ⟨twoWitness {1,-1}, mem_filter.mpr ⟨twoWitness_mem _ _ ?_, ?_⟩⟩
    · simp [reduceCharge]
    · simp [twoWitness,allowsTerm_iff_zero_mem_ofPotentialTerm',ofPotentialTerm']
      exact ⟨1,-1,by simp⟩
  exact_mod_cast hc

/-- A singleton five-bar label fails to be neutral with itself for fiber size above one. -/
lemma lt_liftFactor (h : ℕ) (hh : 1 < h) : directFactor h < liftFactor h := by
  let : NeZero h := ⟨by omega⟩
  have he : 2 ∣ 2*h := dvd_mul_right _ _
  have e := card_exactDirectLifts he 1 0 (by decide) (by decide)
  have f := card_exactLifts he 1 0
  rw [Nat.mul_div_cancel_left _ (by decide)] at e f
  rw [← e, ← f]
  have hc : #((exactLifts he 1 0).filter (fun x => x.AllowsTerm W3)) < #(exactLifts he 1 0) := by
    apply card_lt_card
    refine ⟨filter_subset _ _,fun hsub => ?_⟩
    have bad := (mem_filter.mp (hsub (twoWitness_mem he {1} (by simp [reduceCharge])))).2
    simp [twoWitness,allowsTerm_iff_zero_mem_ofPotentialTerm',ofPotentialTerm'] at bad
    have hx : (2 : ZMod (2*h)) = 0 := by linear_combination -bad
    have ha := (ZMod.natCast_eq_zero_iff 2 (2*h)).mp (by simpa using hx)
    have := Nat.le_of_dvd (by decide : 0 < 2) ha
    omega
  exact_mod_cast hc

/-! ## B. A criterion for a strict difference in the totals -/

open CyclicPairCounts
variable {m : ℕ}

private lemma countW_pos (m : ℕ) [NeZero m] :
    0 < (weinbergCount m : ℤ) ↔ 2 ∣ m ∧ m ≠ 2 ∧ m ≠ 10 := by
  rw [Nat.cast_pos, ← weinbergPairs_nonempty m, ← Finset.card_pos, card_weinbergPairs]
  rfl

private lemma factor_one : directFactor 1 = liftFactor 1 := by
  norm_num [directFactor,liftFactor]

private lemma div_gap (hm : m ∣ n) (hlt : m < n) :
    directFactor (n/m) < liftFactor (n/m) := by
  apply lt_liftFactor
  rw [Nat.lt_div_iff_mul_lt_of_dvd (ne_zero_of_dvd_ne_zero (NeZero.ne n) hm) hm, one_mul]
  exact hlt

private lemma term_nonneg (m : ℕ) (hm : m ∈ n.divisors) :
    0 ≤ (weinbergCount m : ℤ) * liftFactor (n/m) -
      (weinbergCount m : ℤ) * directFactor (n/m) := by
  apply sub_nonneg.mpr
  apply mul_le_mul_of_nonneg_left _ (by exact Nat.cast_nonneg _)
  have hd := Nat.dvd_of_mem_divisors hm
  rcases (Nat.le_of_dvd (NeZero.pos n) hd).eq_or_lt with he | hl
  · rw [he, Nat.div_self (NeZero.pos n),factor_one]
  · exact (div_gap hd hl).le

/-- Some protected spectra require positive insertion depth for the Weinberg term
exactly when a proper divisor supports a projected Weinberg pair. -/
lemma strict_gap_iff (n : ℕ) [NeZero n] :
    #(records n DirectW) < #(records n ReachableW) ↔
      ∃ m, m ∣ n ∧ m < n ∧ 2 ∣ m ∧ m ≠ 2 ∧ m ≠ 10 := by
  rw [← Int.ofNat_lt, count_direct, count_reachable]
  rw [← sub_pos, ← Finset.sum_sub_distrib, Finset.sum_pos_iff_of_nonneg term_nonneg]
  have pos (m : ℕ) (hm : m ∣ n) : 0 < (weinbergCount m : ℤ) ↔ 2 ∣ m ∧ m ≠ 2 ∧ m ≠ 10 := by
    let : NeZero m := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) hm⟩
    exact countW_pos m
  constructor
  · rintro ⟨m,hm,hlt⟩
    have hd := Nat.dvd_of_mem_divisors hm
    have h := sub_pos.mp hlt
    have hw : 0 < (weinbergCount m : ℤ) := by
      by_contra! he
      have e := le_antisymm he (Int.natCast_nonneg _)
      simp [e] at h
    refine ⟨m,hd,?_,(pos m hd).mp hw⟩
    apply lt_of_le_of_ne (Nat.le_of_dvd (NeZero.pos n) hd)
    intro e
    rw [e,Nat.div_self (NeZero.pos n),factor_one] at h
    exact lt_irrefl _ h
  · rintro ⟨m,hd,hl,hw⟩
    exact ⟨m,Nat.mem_divisors.mpr ⟨hd,NeZero.ne n⟩,
      sub_pos.mpr (mul_lt_mul_of_pos_left (div_gap hd hl) ((pos m hd).mpr hw))⟩

/-! ## C. Existence at each cyclic order -/

private lemma total_pos_iff (n : ℕ) [NeZero n]
    (L : ℕ → ℤ) (pos : ∀ h : ℕ, [NeZero h] → 0 < L h) :
    0 < ∑ m ∈ n.divisors, (weinbergCount m : ℤ) * L (n/m) ↔
      2 ∣ n ∧ n ≠ 2 ∧ n ≠ 10 := by
  have hL (m : ℕ) (hm : m ∈ n.divisors) : 0 < L (n/m) := by
    let : NeZero (n/m) := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n)
      (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hm))⟩
    exact pos _
  rw [sum_pos_iff_of_nonneg (fun m hm => mul_nonneg (Int.natCast_nonneg _) (hL m hm).le)]
  constructor
  · rintro ⟨m,hm,hw⟩
    have hd := Nat.dvd_of_mem_divisors hm
    let : NeZero m := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) hd⟩
    have hpos : 0 < (weinbergCount m : ℤ) := (mul_pos_iff_of_pos_right (hL m hm)).mp hw
    obtain ⟨he,h2,h10⟩ := (countW_pos m).mp hpos
    have hn : ¬ n ∣ 10 := by
      intro bad
      have h := hd.trans bad
      have hu := Nat.le_of_dvd (by decide : 0 < 10) h
      interval_cases m <;> omega
    refine ⟨he.trans hd,?_,?_⟩ <;> rintro rfl <;> apply hn <;> decide
  · intro hw
    have hm : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,NeZero.ne n⟩
    exact ⟨n,hm,mul_pos ((countW_pos n).mpr hw) (hL _ hm)⟩

/-- Cyclic orders that permit a protected record with a direct Weinberg term. -/
lemma direct_nonempty (n : ℕ) [NeZero n] :
    (records n DirectW).Nonempty ↔ 2 ∣ n ∧ n ≠ 2 ∧ n ≠ 10 := by
  rw [← card_pos, ← Nat.cast_pos (α := ℤ), count_direct]
  exact total_pos_iff n directFactor positive_directFactor

/-- Allowing arbitrary insertion depth leaves the existence condition unchanged. -/
lemma reachable_nonempty (n : ℕ) [NeZero n] :
    (records n ReachableW).Nonempty ↔ 2 ∣ n ∧ n ≠ 2 ∧ n ≠ 10 := by
  rw [← card_pos, ← Nat.cast_pos (α := ℤ), count_reachable]
  apply total_pos_iff
  intro h _
  rcases (show 1 ≤ h from NeZero.pos h).eq_or_lt with he|hl
  · have eq : h = 1 := by omega
    rw [eq]
    norm_num [liftFactor]
  · exact (positive_directFactor h).trans (lt_liftFactor h hl)
end SuperSymmetry.SU5.ChargeSpectrum
