import Totals
import Delay

/-!
# Exact finite stopping bound for Physlib insertion searches

Before stabilization, the support of the sums gains at least one new charge per step.
The accessible set is the zero fiber of reduction modulo the Yukawa gcd. Consequently
a budget one below that fiber's cardinality is sufficient for every target.
-/

namespace SuperSymmetry.SU5.ChargeSpectrum
open Finset
variable {n : ℕ} (x : ChargeSpectrum (ZMod n))

private def levels (k : ℕ) := (x.ofYukawaTermsNSum k).toFinset

private lemma levels_zero (k : ℕ) : 0 ∈ x.levels k := by
  induction k with
  | zero => simp [levels, ofYukawaTermsNSum]
  | succ k ih =>
    simp only [levels, Multiset.mem_toFinset] at *
    rw [ofYukawaTermsNSum,Multiset.mem_add]
    exact Or.inl ih

private lemma levels_sub (k : ℕ) : x.levels k ⊆ x.levels (k+1) := by
  intro b hb
  simp only [levels,Multiset.mem_toFinset] at *
  rw [ofYukawaTermsNSum,Multiset.mem_add]
  exact Or.inl hb

/-- Equal consecutive supports imply closure under adding any Yukawa charge. -/
private theorem stable (k : ℕ) (hs : x.levels (k+1) ⊆ x.levels k)
    {a : ZMod n} (ha : x.Reaches a) : a ∈ x.levels k := by
  obtain ⟨l,hl⟩ := ha
  induction l generalizing a with
  | zero => simp [ofYukawaTermsNSum] at hl; rw [hl]; exact x.levels_zero k
  | succ l ih =>
    simp only [ofYukawaTermsNSum, Multiset.mem_add, Multiset.mem_bind, Multiset.mem_map] at hl
    rcases hl with h | ⟨b,hb,c,hc,rfl⟩
    · exact ih h
    apply hs
    simp only [levels,Multiset.mem_toFinset, ofYukawaTermsNSum, Multiset.mem_add,
      Multiset.mem_bind, Multiset.mem_map]
    exact Or.inr ⟨b,Multiset.mem_toFinset.mp (ih hb),c,hc,rfl⟩

private lemma growth {a : ZMod n} (ha : x.Reaches a) (k : ℕ) (h : a ∉ x.levels k) :
    k+1 ≤ #(x.levels k) := by
  induction k with
  | zero => simp [levels,ofYukawaTermsNSum]
  | succ k ih =>
    have hs : x.levels k ⊂ x.levels (k+1) :=
      ⟨x.levels_sub k, fun h' => h (x.levels_sub k (x.stable k h' ha))⟩
    exact Nat.succ_le_of_lt ((ih (fun hb => h (x.levels_sub k hb))).trans_lt
      (card_lt_card hs))

variable [NeZero n]

/-- Once the insertion budget is at least the reachable subgroup size minus one,
membership in the finite depth test is equivalent to unrestricted reachability. -/
lemma reaches_iff_bound {k : ℕ} (hk : n / x.yukawaGCD - 1 ≤ k) (a : ZMod n) :
    x.Reaches a ↔ a ∈ x.ofYukawaTermsNSum k := by
  refine ⟨fun ha => ?_, fun h => ⟨k,h⟩⟩
  have hm : x.yukawaGCD ∣ n := Nat.gcd_dvd_left _ _
  let _ : NeZero x.yukawaGCD := ⟨Nat.ne_of_gt (Nat.pos_of_dvd_of_pos hm (NeZero.pos n))⟩
  let F : Finset (ZMod n) := {b | reduceCharge hm b = 0}
  have hF (b) : b ∈ F ↔ x.Reaches b := by
    simp only [F,mem_filter,mem_univ,true_and,x.reaches_iff hm rfl]
    rfl
  rw [← Multiset.mem_toFinset]
  change a ∈ x.levels k
  by_contra h
  have inc : x.levels k ⊂ F := by
    refine ⟨fun b hb => (hF b).mpr ⟨k,Multiset.mem_toFinset.mp hb⟩, ?_⟩
    intro hf
    exact h (hf ((hF a).mpr ha))
  have hl := (x.growth ha k h).trans_lt (card_lt_card inc)
  rw [show #F = n / x.yukawaGCD from residueFiber_card hm 0] at hl
  omega

lemma reaches_iff_n_sub_one (a : ZMod n) :
    x.Reaches a ↔ a ∈ x.ofYukawaTermsNSum (n-1) :=
  x.reaches_iff_bound (Nat.sub_le_sub_right (Nat.div_le_self _ _) 1) a

lemma anyLevel_iff_bound {k : ℕ} (hk : n / x.yukawaGCD - 1 ≤ k) :
    (∃ l, x.YukawaGeneratesDangerousAtLevel l) ↔ x.YukawaGeneratesDangerousAtLevel k := by
  refine ⟨?_, fun h => ⟨k,h⟩⟩
  simp only [yukawaGeneratesDangerousAtLevel_iff_toFinset,ne_empty_iff_nonempty,
    Finset.Nonempty,mem_inter,Multiset.mem_toFinset]
  rintro ⟨l,a,ha,hb⟩
  exact ⟨a,(x.reaches_iff_bound hk a).mp ⟨l,ha⟩,hb⟩

lemma protected_iff_bound {k : ℕ} (hk : n / x.yukawaGCD - 1 ≤ k) :
    x.Protected ↔ x.IsComplete ∧ ¬ x.IsPhenoConstrained ∧
      ¬ x.YukawaGeneratesDangerousAtLevel k := by
  rw [Protected, ← not_exists, x.anyLevel_iff_bound hk]

open CyclicDelay PotentialTerm

/-- A single target can require all n−1 steps. This says nothing about the first
occurrence of *any* dangerous term in the same example. -/
lemma mu_bound_sharp (n : ℕ) [NeZero n] (k : ℕ) :
    let y := single (-1 : ZMod n) 0 2 0
    (∃ a ∈ y.ofPotentialTerm' μ, a ∈ y.ofYukawaTermsNSum k) ↔ n-1 ≤ k := by
  intro y
  have hY (w : ZMod n) : w ∈ y.ofYukawaTerms ↔ w = 0 ∨ w = 1 := by
    rw [single_sources]
    grind
  have hμ (w : ZMod n) : w ∈ y.ofPotentialTerm' μ ↔ w = -1 := by
    simp [y,single,ofPotentialTerm']
  simp only [hμ, mem_steps y 1 hY, nsmul_eq_mul, mul_one, exists_eq_left]
  constructor
  · rintro ⟨j,hj,h⟩
    have hd : n ∣ j+1 := by
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,← h,neg_add_cancel]
    have := Nat.le_of_dvd (by omega : 0 < j+1) hd
    omega
  · intro hk
    refine ⟨n-1,hk,?_⟩
    rw [Nat.cast_sub (NeZero.pos n),ZMod.natCast_self,Nat.cast_one,zero_sub]

end SuperSymmetry.SU5.ChargeSpectrum
