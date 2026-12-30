import Criterion
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-! Double counting with the actual all-orders charge predicate. -/
open Finset
namespace SuperSymmetry.SU5.ChargeSpectrum

variable {n m : ℕ} [NeZero n]

open scoped Classical in
/-- Every tuple is counted once. The two matter components are finite sets. -/
noncomputable def records (n : ℕ) [NeZero n] (P : ChargeSpectrum (ZMod n) → Prop) :
    Finset (ChargeSpectrum (ZMod n)) := (ofFinset univ univ).filter P

lemma mem_records (P : ChargeSpectrum (ZMod n) → Prop) (x : ChargeSpectrum (ZMod n)) :
    x ∈ records n P ↔ P x := by
  classical
  simp [records, mem_ofFinset_iff]

omit [NeZero n] in
lemma gcd_dvd_size (x : ChargeSpectrum (ZMod n)) : x.yukawaGCD ∣ n := Nat.gcd_dvd_left _ _

/-- The fiber for a particular projected pair, allowing an additional predicate
on the original record. -/
noncomputable def piece (hm : m ∣ n) (Q : ChargeSpectrum (ZMod n) → Prop)
    (p : ZMod m × ZMod m) :=
  records n fun x => x.yukawaGCD = m ∧
    x.map (ZMod.castHom hm (ZMod m)).toAddMonoidHom = reducedPair (p.1+2*p.2) p.2 ∧ Q x

lemma split_one (P Q : ChargeSpectrum (ZMod n) → Prop)
    (complete : ∀ x, P x → x.IsComplete)
    (hm : m ∣ n) (s : Finset (ZMod m × ZMod m))
    (equiv : ∀ x : ChargeSpectrum (ZMod n), x.yukawaGCD = m → ∀ b t : ZMod m,
      x.map (ZMod.castHom hm (ZMod m)).toAddMonoidHom = reducedPair (b+2*t) t →
      (P x ↔ (b,t) ∈ s ∧ Q x)) :
    #{x ∈ records n P | x.yukawaGCD = m} = ∑ p ∈ s, #(piece hm Q p) := by
  have eq : {x ∈ records n P | x.yukawaGCD = m} = s.biUnion (piece hm Q) := by
    ext x
    simp only [mem_filter,mem_records,mem_biUnion,piece]
    constructor
    · rintro ⟨h,hg⟩
      obtain ⟨f,t,hp⟩ := (reducedPair_exists_iff hm x).mpr
        ⟨complete x h,dvd_of_eq hg.symm⟩
      have hq : x.map (ZMod.castHom hm (ZMod m)).toAddMonoidHom =
          reducedPair (f-2*t+2*t) t := by simpa using hp
      obtain ⟨hs,hQ⟩ := (equiv x hg _ _ hq).mp h
      exact ⟨(f-2*t,t),hs,hg,hq,hQ⟩
    · rintro ⟨⟨b,t⟩,hs,hg,hp,hq⟩
      exact ⟨(equiv x hg b t hp).mpr ⟨hs,hq⟩,hg⟩
  rw [eq]
  apply card_biUnion
  intro a _ b _ h
  apply Finset.disjoint_left.mpr
  intro x ha hb
  simp only [piece,mem_records] at ha hb
  obtain ⟨he,ht⟩ := reducedPair_inj.mp (ha.2.1.symm.trans hb.2.1)
  rw [ht] at he
  exact h (Prod.ext (add_right_cancel he) ht)

/-- Count by exact index and then by the projected pair. A common fiber size
may depend on the divisor but cannot depend on the chosen admissible pair. -/
lemma assemble (P Q : ChargeSpectrum (ZMod n) → Prop)
    (complete : ∀ x, P x → x.IsComplete)
    (pairs : ∀ m : ℕ, [NeZero m] → Finset (ZMod m × ZMod m))
    (B : ℕ → ℕ) (L : ℕ → ℤ)
    (base : ∀ m : ℕ, [NeZero m] → (pairs m).card = B m)
    (equiv : ∀ m : ℕ, [NeZero m] → ∀ hm : m ∣ n,
      ∀ x : ChargeSpectrum (ZMod n), x.yukawaGCD = m → ∀ b t : ZMod m,
      x.map (ZMod.castHom hm (ZMod m)).toAddMonoidHom = reducedPair (b+2*t) t →
      (P x ↔ (b,t) ∈ pairs m ∧ Q x))
    (fiber : ∀ m : ℕ, [NeZero m] → ∀ hm : m ∣ n, ∀ p ∈ pairs m,
       (#(piece hm Q p) : ℤ) = L (n/m)) :
    (#(records n P) : ℤ) = ∑ m ∈ n.divisors, (B m : ℤ) * L (n/m) := by
  have maps : Set.MapsTo yukawaGCD (records n P) n.divisors := fun x _ =>
    Nat.mem_divisors.mpr ⟨gcd_dvd_size x, NeZero.ne n⟩
  rw [card_eq_sum_card_fiberwise maps, Nat.cast_sum]
  apply sum_congr rfl
  intro m h
  have hm := (Nat.mem_divisors.mp h).1
  let _ : NeZero m := ⟨Nat.ne_of_gt (Nat.pos_of_dvd_of_pos hm (NeZero.pos n))⟩
  rw [split_one P Q complete hm (pairs m) (equiv m hm), Nat.cast_sum]
  calc
    _ = ∑ _p ∈ pairs m, L (n/m) := sum_congr rfl (fiber m hm)
    _ = _ := by rw [sum_const, base, nsmul_eq_mul]
end SuperSymmetry.SU5.ChargeSpectrum
