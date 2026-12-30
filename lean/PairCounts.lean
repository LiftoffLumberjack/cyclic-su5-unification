import Mathlib.Tactic.IntervalCases
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Exact counts for projected cyclic charge pairs

Count the residual charge pairs accepted by the all-orders selection rule.

## i. Overview

In the residual cyclic group use coordinates `b = f - 2t` and `t`. Four projected
terms must be nonzero. The Weinberg operator requires the extra equality `2b = 0`.
Pairs related by a change of charge convention are counted separately.

## ii. Key results

* `card_goodPairs` counts projected pairs before lifting to the original group.
* `card_weinbergPairs` adds the residual Weinberg condition.

## iii. Table of contents

* A. Kernels and graphs
* B. Projected pairs
* C. Weinberg condition

## iv. References

Cyclic charges beyond four insertions, working note, 30 December 2026, pp. 3–5.
-/

namespace CyclicPairCounts

open Finset

variable (m : ℕ) [NeZero m]

/-! ## A. Kernels and graphs -/

/-- The residues annihilated by multiplication by a given natural number. -/
def killed (a : ℕ) : Finset (ZMod m) := univ.filter (fun t => (a : ZMod m) * t = 0)

private lemma killed_iff (a : ℕ) (x : ZMod m) :
    x ∈ killed m a ↔ m / m.gcd a ∣ x.val := by
  rw [← ZMod.addOrderOf_coe a (NeZero.ne m), addOrderOf_dvd_iff_nsmul_eq_zero]
  simp [killed, nsmul_eq_mul, mul_comm]

/-- The kernel consists of the first gcd-many multiples of the additive order. -/
lemma card_killed (a : ℕ) : (killed m a).card = m.gcd a := by
  let r := m / m.gcd a
  have hr : r * m.gcd a = m := Nat.div_mul_cancel (Nat.gcd_dvd_left m a)
  have rp : 0 < r := Nat.pos_of_ne_zero fun h => by
    rw [h, zero_mul] at hr
    exact NeZero.ne m hr.symm
  have small (i : ℕ) (hi : i ∈ range (m.gcd a)) : r * i < m :=
    (Nat.mul_lt_mul_of_pos_left (mem_range.mp hi) rp).trans_eq hr
  have val (i : ℕ) (hi : i ∈ range (m.gcd a)) :
      ((r * i : ℕ) : ZMod m).val = r * i :=
    ZMod.val_natCast_of_lt (small i hi)
  conv_rhs => rw [← card_range (m.gcd a)]
  symm
  refine card_bij (fun i _ => ((r * i : ℕ) : ZMod m)) ?_ ?_ ?_
  · intro i hi
    rw [killed_iff, val i hi]
    exact dvd_mul_right r i
  · intro i hi j hj eq
    apply Nat.eq_of_mul_eq_mul_left rp
    rw [← val i hi, ← val j hj, eq]
  · intro x hx
    obtain ⟨i, hi⟩ := (killed_iff m a x).mp hx
    refine ⟨i, mem_range.mpr (Nat.lt_of_mul_lt_mul_left (a := r) ?_), ?_⟩
    · rw [hr, ← hi]
      exact x.val_lt
    · rw [← hi, ZMod.natCast_zmod_val]

omit [NeZero m] in
private lemma gcd_ten : m.gcd 10 = m.gcd 5 * m.gcd 2 := by
  have h := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime
    (x := m.gcd 10) (show Nat.Coprime 5 2 by decide)).mpr (Nat.gcd_dvd_right m 10)
  rw [Nat.gcd_assoc, Nat.gcd_assoc] at h
  exact h.symm

/-- The residues outside a multiplication kernel. -/
def live (a : ℕ) : Finset (ZMod m) := univ.filter (fun t => (a : ZMod m) * t ≠ 0)

private lemma card_live (a : ℕ) : (live m a).card = m - m.gcd a := by
  have h : (killed m a).card + (live m a).card = m := by
    rw [killed, live, card_filter_add_card_filter_not, card_univ, ZMod.card]
  rw [card_killed] at h
  omega

private lemma cardAfterExclusion {α : Type} (s : Finset α) (p : α → Prop)
    [DecidablePred p] : (s.filter (fun x => ¬ p x)).card =
      s.card - (s.filter p).card := by
  have h := card_filter_add_card_filter_not (s := s) p
  omega

/-! ## B. Projected pairs -/

/-- The four inequalities encoding all-order protection at the quotient level. -/
def goodPairs : Finset (ZMod m × ZMod m) :=
  univ.filter (fun x => x.1 ≠ 0 ∧ 5 * x.2 ≠ 0 ∧ x.1 + 5 * x.2 ≠ 0 ∧ 2 * x.1 + 5 * x.2 ≠ 0)

/-- The set before either of the two oblique lines has been removed. -/
private def base : Finset (ZMod m × ZMod m) :=
  (univ.erase (0 : ZMod m)) ×ˢ live m 5

/-- The set after removing the first oblique line. -/
private def first : Finset (ZMod m × ZMod m) :=
  (base m).filter (fun x => x.1 + 5 * x.2 ≠ 0)

private lemma card_first : (first m).card = (m - 2) * (m - m.gcd 5) := by
  have graph : ((base m).filter (fun x => x.1 + 5 * x.2 = 0)).card =
      (live m 5).card := by
    symm
    refine card_bij (fun t _ => (-(5 * t), t)) ?_ ?_ ?_
    · intro t ht
      simp [base, live] at ht ⊢
      exact ht
    · intro a _ b _ h
      exact congrArg Prod.snd h
    · rintro ⟨b,t⟩ h
      simp [base,live] at h
      exact ⟨t, by simpa [live] using h.1.2, Prod.ext (eq_neg_of_add_eq_zero_left h.2).symm rfl⟩
  rw [first, cardAfterExclusion, graph, base, card_product, card_erase_of_mem (mem_univ _),
    card_univ, ZMod.card, card_live]
  conv_rhs => rw [show m - 2 = m - 1 - 1 by omega, Nat.sub_mul, one_mul]

/-- Points on the last excluded line have a unique parameter s with
`(b,t) = (5s, -2s)`. The condition `5t ≠ 0` is exactly `10s ≠ 0`. -/
private lemma card_last_line :
    ((first m).filter (fun x => 2 * x.1 + 5 * x.2 = 0)).card = (live m 10).card := by
  symm
  refine card_bij (fun s _ => (5 * s, -(2 * s))) ?_ ?_ ?_
  · intro s hs
    simp [live] at hs
    have hs5 : 5 * s ≠ 0 := by
      intro h
      exact hs (by linear_combination 2 * h)
    have hneg : 5 * -(2 * s) ≠ 0 := by
      intro h
      exact hs (by linear_combination -h)
    have hsum : 5 * s + 5 * -(2 * s) ≠ 0 := by
      intro h
      exact hs5 (by linear_combination -h)
    simp only [first, base, live, mem_filter, mem_product, mem_erase, mem_univ,
      Nat.cast_ofNat, and_true, true_and]
    exact ⟨⟨⟨hs5,hneg⟩,hsum⟩,by ring⟩
  · intro a _ b _ h
    have h1 : 5 * a = 5 * b := congrArg Prod.fst h
    have h2 : -(2 * a) = -(2 * b) := congrArg Prod.snd h
    linear_combination h1 + 2 * h2
  · rintro ⟨b,t⟩ h
    simp [first,base,live] at h
    have hz := h.2
    refine ⟨b + 2 * t, ?_, Prod.ext ?_ ?_⟩
    · simp [live]
      intro bad
      exact h.1.1.2 (by linear_combination 5 * hz - bad)
    · change 5 * (b + 2 * t) = b
      linear_combination 2 * hz
    · change -(2 * (b + 2 * t)) = t
      linear_combination -hz

/-- The closed projected count B(m), with natural subtraction. -/
lemma card_goodPairs :
    (goodPairs m).card =
      (m - m.gcd 5) * (m - 2) + m.gcd 5 * m.gcd 2 - m := by
  have decomp : goodPairs m = (first m).filter (fun x => 2 * x.1 + 5 * x.2 ≠ 0) := by
    ext ⟨b,t⟩
    simp [goodPairs, first, base, live, and_assoc]
  rw [decomp, cardAfterExclusion, card_last_line, card_first, card_live,
    gcd_ten, mul_comm (m-2)]
  have hle : m.gcd 5 * m.gcd 2 ≤ m := by
    rw [← gcd_ten]
    exact Nat.le_of_dvd (NeZero.pos m) (Nat.gcd_dvd_left _ _)
  omega

/-! ## C. Weinberg condition -/

/-- Projected pairs that additionally allow the Weinberg charge. -/
def weinbergPairs : Finset (ZMod m × ZMod m) :=
  (goodPairs m).filter (fun x => 2 * x.1 = 0)

/-- Nonzero residues of order two paired with a residue surviving the 5-test. -/
private def torsionBase : Finset (ZMod m × ZMod m) :=
  ((killed m 2).erase 0) ×ˢ live m 5

private lemma weinberg_restriction :
    weinbergPairs m = (torsionBase m).filter (fun x => x.1 + 5 * x.2 ≠ 0) := by
  ext ⟨b,t⟩
  by_cases h : 2 * b = 0 <;>
    simp [weinbergPairs, goodPairs, torsionBase, live, killed, h, and_assoc]
  tauto

private lemma torsion_graph :
    ((torsionBase m).filter (fun x => x.1 + 5 * x.2 = 0)).card =
      ((killed m 10) \ (killed m 5)).card := by
  symm
  refine card_bij (fun t _ => (-(5 * t), t)) ?_ ?_ ?_
  · intro t ht
    simp [killed] at ht
    have h : 2 * -(5 * t) = 0 := by linear_combination -ht.1
    simp [torsionBase, live, killed, h, ht.2]
  · intro a _ b _ h
    exact congrArg Prod.snd h
  · rintro ⟨b,t⟩ h
    simp [torsionBase,live,killed] at h
    refine ⟨t, ?_, Prod.ext (eq_neg_of_add_eq_zero_left h.2).symm rfl⟩
    simp [killed]
    exact ⟨by linear_combination 2 * h.2 - h.1.1.2, h.1.2⟩

/-- The projected count C(m) of surviving pairs with reachable Weinberg term. -/
lemma card_weinbergPairs :
    (weinbergPairs m).card = if 2 ∣ m then m - 2 * m.gcd 5 else 0 := by
  have hsub : killed m 5 ⊆ killed m 10 := by
    intro t ht
    simp [killed] at ht ⊢
    linear_combination 2 * ht
  have hzero : (0 : ZMod m) ∈ killed m 2 := by simp [killed]
  rw [weinberg_restriction, cardAfterExclusion, torsion_graph, card_sdiff_of_subset hsub,
    torsionBase, card_product, card_erase_of_mem hzero, card_killed, card_live,
    card_killed, card_killed, gcd_ten]
  split
  next h =>
    rw [Nat.gcd_eq_right h, show 2 - 1 = (1 : ℕ) by decide, one_mul]
    omega
  next h =>
    have hg : m.gcd 2 = 1 := ((Nat.prime_two.coprime_iff_not_dvd).mpr h).symm
    simp [hg]

/-- The projected all-order filter can hold exactly at these cyclic sizes. -/
lemma goodPairs_nonempty :
    (goodPairs m).Nonempty ↔ m = 4 ∨ 6 ≤ m := by
  rw [← Finset.card_pos, card_goodPairs]
  by_cases h : 6 ≤ m
  · have h1 : m.gcd 5 ≤ 5 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right _ _)
    have h2 : 1 ≤ m.gcd 2 := Nat.gcd_pos_of_pos_left _ (by omega)
    have h3 := Nat.mul_le_mul_left (m.gcd 5) h2
    have h4 := Nat.mul_le_mul_left (m - m.gcd 5) (show 2 ≤ m - 2 by omega)
    omega
  · have hm := NeZero.pos m
    interval_cases m <;> decide

/-- Extra Weinberg neutrality excludes odd orders and the even divisors of ten. -/
lemma weinbergPairs_nonempty :
    (weinbergPairs m).Nonempty ↔ 2 ∣ m ∧ m ≠ 2 ∧ m ≠ 10 := by
  rw [← Finset.card_pos, card_weinbergPairs]
  by_cases h : 11 ≤ m
  · have h1 : m.gcd 5 ≤ 5 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right _ _)
    split <;> omega
  · have hm := NeZero.pos m
    interval_cases m <;> decide

end CyclicPairCounts
