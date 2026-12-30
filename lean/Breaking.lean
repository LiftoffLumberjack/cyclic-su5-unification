import Benchmarks

/-! Controlled sensitivity calculation for a hypothetical field factor
of physical R charge +2. Order is the power of that one factor. -/
namespace RSelection
open SuperSymmetry.SU5 SuperSymmetry.SU5.ChargeSpectrum
open SuperSymmetry.SU5.PotentialTerm

variable {n : ℕ}

/-- First insertion order at which a superpotential monomial of charge q
can have charge two by adding copies of a single physical +2 factor. -/
def FirstHit (q : ZMod n) (j : ℕ) : Prop :=
  q + (j : ZMod n)*2 = 2 ∧ ∀ i : ℕ, i < j → q + (i : ZMod n)*2 ≠ 2

lemma first_W1 (hn : 2 < n) : FirstHit (0 : ZMod n) 1 := by
  refine ⟨by simp,?_⟩
  intro i hi
  have ne : (2 : ZMod n) ≠ 0 := by
    intro h
    have h2 : ((2 : ℕ) : ZMod n) = 0 := by simpa using h
    have dvd := (ZMod.natCast_eq_zero_iff _ _).mp h2
    have := Nat.le_of_dvd (by decide : 0 < 2) dvd
    omega
  rw [show i=0 by omega]
  simpa using ne.symm

lemma mu_test (i : ℕ) :
    (4 : ZMod n) + (i : ZMod n)*2 = 2 ↔ n ∣ 2*(i+1) := by
  rw [← sub_eq_zero,← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [show (4 : ZMod n) + i*2 - 2 = 2*((i : ZMod n)+1) by ring]

lemma first_mu (hn : 2 < n) (he : 2 ∣ n) :
    FirstHit (4 : ZMod n) (n/2-1) := by
  constructor
  · rw [mu_test]
    exact dvd_of_eq (by omega)
  · intro i hi hj
    have := Nat.le_of_dvd (by omega : 0 < 2*(i+1)) ((mu_test i).mp hj)
    omega

/-- Uses the two allowed Yukawas and the Higgs sum from Lee et al.
Eq. (2.8a) as inputs, without deriving or assuming any decay amplitude. -/
lemma extra_factor (t f h d : ZMod n) (hn : 2 < n) (he : 2 ∣ n)
    (top : h+t+t=2) (bottom : d+f+t=2) (higgs : h+d=4) :
    FirstHit (f+t+t+t) 1 ∧ FirstHit (h+d) (n/2-1) := by
  rw [higgs,show f+t+t+t=0 by grind]
  exact ⟨first_W1 hn,first_mu hn he⟩

lemma quoted_benchmarks :
    (0+0:ZMod 4)=4 ∧ (4+0:ZMod 6)=4 ∧
    (0+4:ZMod 8)=4 ∧ (4+0:ZMod 12)=4 ∧ (16+12:ZMod 24)=4 := by decide
end RSelection
