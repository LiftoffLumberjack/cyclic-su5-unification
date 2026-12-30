/-
Delays for cyclic SU(5) charges. All predicates are those of Physlib.
Direct checks apply to eight terms. The insertion test concerns only
the six superpotential targets selected by Physlib.
-/
import Physlib.Particles.SuperSymmetry.SU5.ChargeSpectrum.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace CyclicDelay

open SuperSymmetry.SU5
open SuperSymmetry.SU5.ChargeSpectrum
open SuperSymmetry.SU5.PotentialTerm

/-- A complete record with one charge of each matter type. -/
def single {A : Type} (d u f t : A) : ChargeSpectrum A :=
  ⟨some d, some u, {f}, {t}⟩

private theorem single_complete {A : Type} (d u f t : A) :
    (single d u f t).IsComplete := by
  simp [single, IsComplete]

section
variable {A : Type} [AddCommGroup A] (d u f t z : A)

lemma single_sources :
    z ∈ (single d u f t).ofYukawaTerms ↔
    z = -u+t+t ∨ z = d+f+t := by
  simp [single, ofYukawaTerms, ofPotentialTerm']

lemma single_targets :
    z ∈ (single d u f t).phenoConstrainingChargesSP ↔
    z = d-u ∨ z = -u+f ∨ z = f+f+t ∨ z = d+t+t+t ∨
    z = d-u-u+f ∨ z = f+t+t+t := by
  simp [single, phenoConstrainingChargesSP, ofPotentialTerm']

lemma single_direct [DecidableEq A] :
    (single d u f t).IsPhenoConstrained ↔
    0 ∈ (single d u f t).phenoConstrainingChargesSP ∨
    0 = -f+t+t ∨ 0 = d+u+t := by
  simp [single, IsPhenoConstrained, allowsTerm_iff_zero_mem_ofPotentialTerm',
    phenoConstrainingChargesSP, ofPotentialTerm', or_left_comm, or_comm, eq_comm]

/-- Support of the multiset of sums, if the sources have values zero and a. -/
lemma mem_steps (x : ChargeSpectrum A) (a : A)
    (hs : ∀ w, w ∈ x.ofYukawaTerms ↔ w = 0 ∨ w = a) (k : ℕ) (w : A) :
    w ∈ x.ofYukawaTermsNSum k ↔ ∃ j : ℕ, j ≤ k ∧ w = j • a := by
  induction k generalizing w with
  | zero => simp [ofYukawaTermsNSum]
  | succ k ih =>
    simp only [ofYukawaTermsNSum, Multiset.mem_add, Multiset.mem_bind, Multiset.mem_map]
    constructor
    · rintro (h | ⟨v, hv, s, hS, rfl⟩)
      · obtain ⟨j,hj,rfl⟩ := (ih _).mp h
        exact ⟨j, by omega, rfl⟩
      · obtain ⟨j,hj,rfl⟩ := (ih _).mp hv
        rcases (hs _).mp hS with rfl | rfl
        · exact ⟨j, by omega, add_zero _⟩
        · exact ⟨j+1, by omega, (succ_nsmul _ _).symm⟩
    · rintro ⟨j,hj,rfl⟩
      cases j with
      | zero => exact Or.inl ((ih _).mpr ⟨0, by omega, rfl⟩)
      | succ j =>
        exact Or.inr ⟨j • a, (ih _).mpr ⟨j, by omega, rfl⟩,
          a, (hs _).mpr (Or.inr rfl), (succ_nsmul _ _).symm⟩

lemma danger_steps [DecidableEq A] (x : ChargeSpectrum A) (a : A)
    (hs : ∀ w, w ∈ x.ofYukawaTerms ↔ w = 0 ∨ w = a) (k : ℕ) :
    x.YukawaGeneratesDangerousAtLevel k ↔
    ∃ j : ℕ, j ≤ k ∧ (j • a) ∈ x.phenoConstrainingChargesSP := by
  rw [yukawaGeneratesDangerousAtLevel_iff_toFinset, Finset.ne_empty_iff_nonempty]
  simp only [Finset.Nonempty, Finset.mem_inter, Multiset.mem_toFinset, mem_steps x a hs]
  constructor
  · rintro ⟨w, ⟨j,hj,rfl⟩, hw⟩
    exact ⟨j,hj,hw⟩
  · rintro ⟨j,hj,hw⟩
    exact ⟨_, ⟨j,hj,rfl⟩, hw⟩

end

/-- A cyclic record parameterized by the desired first failure depth. -/
def family (D : ℕ) : ChargeSpectrum (ZMod (10 * (D + 1))) := single 13 8 (-7) 4

private theorem family_sources (D : ℕ) (w : ZMod (10 * (D + 1))) :
    w ∈ (family D).ofYukawaTerms ↔ w = 0 ∨ w = 10 := by
  rw [family, single_sources]
  have h₀ : (-8+4+4 : ZMod (10 * (D+1))) = 0 := by ring
  have h₁ : (13 + -7 + 4 : ZMod (10 * (D+1))) = 10 := by ring
  rw [h₀, h₁]

/-- All targets except the two copies of -10 have image 5 modulo 10. -/
private theorem hit_iff (D j : ℕ) :
    (j • (10 : ZMod (10 * (D + 1)))) ∈ (family D).phenoConstrainingChargesSP ↔
    j • (10 : ZMod (10 * (D + 1))) = -10 := by
  let p := ZMod.castHom (dvd_mul_right 10 (D+1)) (ZMod 10)
  have hp : p (j • (10 : ZMod (10 * (D + 1)))) = 0 := by
    rw [map_nsmul, map_ofNat, show (10 : ZMod 10) = 0 from by decide, smul_zero]
  rw [family, single_targets]
  constructor
  · rintro (h | h | h | h | h | h)
    · rw [h, map_sub, map_ofNat, map_ofNat] at hp
      exact False.elim ((by decide : (13 - 8 : ZMod 10) ≠ 0) hp)
    · rw [h, map_add, map_neg, map_neg, map_ofNat, map_ofNat] at hp
      exact False.elim ((by decide : (-8 + -7 : ZMod 10) ≠ 0) hp)
    · rw [h]; ring
    · rw [h] at hp
      simp only [map_add, map_ofNat] at hp
      exact False.elim ((by decide : (13+4+4+4 : ZMod 10) ≠ 0) hp)
    · rw [h]; ring
    · rw [h] at hp
      simp only [map_add, map_neg, map_ofNat] at hp
      exact False.elim ((by decide : (-7+4+4+4 : ZMod 10) ≠ 0) hp)
  · intro h
    exact Or.inr (Or.inr (Or.inl (by rw [h]; ring)))

private theorem close_cycle (D j : ℕ) :
    j • (10 : ZMod (10 * (D + 1))) = -10 ↔ (10 * (D + 1)) ∣ (10 * (j + 1)) := by
  rw [← ZMod.natCast_eq_zero_iff, ← add_eq_zero_iff_eq_neg]
  have h : ((10 * (j+1) : ℕ) : ZMod (10 * (D+1))) =
      j • (10 : ZMod (10 * (D+1))) + 10 := by
    simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    ring
  rw [h]

/-- The first positive failure may be postponed to any chosen D. -/
lemma delay_iff (D k : ℕ) :
    (family D).YukawaGeneratesDangerousAtLevel k ↔ D ≤ k := by
  rw [danger_steps _ 10 (family_sources D)]
  constructor
  · rintro ⟨j,hj,h⟩
    rw [hit_iff, close_cycle] at h
    have := Nat.le_of_dvd (by omega : 0 < 10 * (j+1)) h
    omega
  · intro h
    exact ⟨D,h,(hit_iff D D).mpr ((close_cycle D D).mpr dvd_rfl)⟩

lemma delay_direct (D : ℕ) (hD : 0 < D) : ¬ (family D).IsPhenoConstrained := by
  let p := ZMod.castHom (dvd_mul_right 10 (D+1)) (ZMod 10)
  rw [family, single_direct]
  rintro (h | h | h)
  · have hh : 0 • (10 : ZMod (10 * (D + 1))) ∈ (family D).phenoConstrainingChargesSP := by
      rw [zero_smul]
      exact h
    have h0 := (danger_steps _ 10 (family_sources D) 0).mpr ⟨0, le_rfl, hh⟩
    exact (Nat.not_le.mpr hD) ((delay_iff _ _).mp h0)
  · have hh := congrArg p h
    simp only [map_zero, map_add, map_neg, map_ofNat] at hh
    exact (by decide : (0 : ZMod 10) ≠ - -7+4+4) hh
  · have hh := congrArg p h
    simp only [map_zero, map_add, map_ofNat] at hh
    exact (by decide : (0 : ZMod 10) ≠ 13+8+4) hh

/-- For each finite cutoff L, a complete record passes through L but fails at L+1. -/
lemma no_uniform_cutoff (L : ℕ) :
    ∃ (n : ℕ) (_ : NeZero n) (x : ChargeSpectrum (ZMod n)), x.IsComplete ∧
      ¬ x.IsPhenoConstrained ∧ ¬ x.YukawaGeneratesDangerousAtLevel L ∧
      x.YukawaGeneratesDangerousAtLevel (L+1) := by
  exact ⟨10 * (L+1+1), inferInstance, family (L+1), single_complete _ _ _ _,
    delay_direct _ (by omega), (delay_iff _ _).not.mpr (by omega),
    (delay_iff _ _).mpr le_rfl⟩

/-- The explicit order-twelve example in the note. -/
def twelve : ChargeSpectrum (ZMod 12) := single 1 8 5 4

private theorem twelve_sources (w : ZMod 12) :
    w ∈ twelve.ofYukawaTerms ↔ w = 0 ∨ w = 10 := by
  rw [twelve, single_sources]
  rw [show (-8+4+4 : ZMod 12) = 0 by decide, show (1+5+4 : ZMod 12) = 10 by decide]

lemma mem_four {n : ℕ} [NeZero n] (x : ChargeSpectrum (ZMod n)) :
    x ∈ ZModCharges n ↔ x.IsComplete ∧ ¬ x.IsPhenoConstrained ∧
      ¬ x.YukawaGeneratesDangerousAtLevel 4 := by
  simp [ZModCharges, mem_ofFinset_iff]

lemma twelve_passes : twelve ∈ ZModCharges 12 := by
  rw [mem_four]
  refine ⟨single_complete _ _ _ _, ?_, ?_⟩
  · rw [twelve, single_direct, single_targets]
    decide
  · rw [danger_steps _ 10 twelve_sources]
    rintro ⟨j,hj,h⟩
    rw [twelve, single_targets] at h
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> revert h <;> decide

lemma twelve_fails : twelve.YukawaGeneratesDangerousAtLevel 5 := by
  rw [danger_steps _ 10 twelve_sources]
  refine ⟨5,le_rfl,?_⟩
  rw [twelve, single_targets]
  decide

end CyclicDelay
