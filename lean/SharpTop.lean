import Sharp
/-! Direct top Yukawa refinement when the group order is coprime to five. -/
namespace Cut
open SuperSymmetry.SU5 SuperSymmetry.SU5.ChargeSpectrum CyclicDelay
open SuperSymmetry.SU5.PotentialTerm

variable {n : ℕ} [NeZero n]

def WithTop (X : ChargeSpectrum (ZMod n)) :=
  X.IsComplete ∧ ¬ X.IsPhenoConstrained ∧ X.AllowsTerm topYukawa

omit [NeZero n] in
lemma topExample {t x y b : ZMod n} {m : ℕ} (hm : 1 < m) (eq : 5*t = b-x-y)
    (cond : ∀ j : ℕ, j ≤ m →
      ((j : ZMod n)*b = x ∨ (j : ZMod n)*b = y ∨ (j : ZMod n)*b = b+y-x ∨
      (j : ZMod n)*b = b-y ∨ (j : ZMod n)*b = x+y ∨ (j : ZMod n)*b = b-x ↔ j=m)) :
    ∃ X : ChargeSpectrum (ZMod n), WithTop X ∧ FirstHit X m := by
  let u := t+t
  let d := u+x
  let f := u+y
  let X := single d u f t
  have top : -u+t+t = 0 := by dsimp [u]; ring
  have bot : d+f+t = b := by dsimp [d,f,u]; grind
  have source (v) : v ∈ X.ofYukawaTerms ↔ v = 0 ∨ v = b := by
    rw [single_sources,top,bot]
  have test (j : ℕ) (hj : j ≤ m) : j • b ∈ X.phenoConstrainingChargesSP ↔ j=m := by
    rw [nsmul_eq_mul,single_targets,← cond j hj]
    dsimp [d,f] at *
    grind
  have ny : (0:ZMod n) ≠ y := by
    have z := (cond 0 (by omega)).mp
    rw [Nat.cast_zero,zero_mul] at z
    exact fun e => (by omega : 0 ≠ m) (z (.inr (.inl e)))
  have by' : b ≠ y := by
    have z := (cond 1 (by omega)).mp
    rw [Nat.cast_one,one_mul] at z
    exact fun e => (by omega : 1 ≠ m) (z (.inr (.inl e)))
  refine ⟨X,⟨by simp [X,single,IsComplete],?_,?_⟩,?_,?_⟩
  · rw [single_direct]
    have nz := (test 0 (by omega)).not.mpr (by omega)
    rw [zero_smul] at nz
    dsimp [X,d,f] at nz bot ⊢
    grind
  · simp [X,allowsTerm_iff_zero_mem_ofPotentialTerm',single,ofPotentialTerm',top]
  · exact (danger_steps X b source _).mpr ⟨m,le_rfl,(test m le_rfl).mpr rfl⟩
  · intro i hi h
    obtain ⟨j,hj,e⟩ := (danger_steps X b source _).mp h
    have := (test j (by omega)).mp e
    omega

omit [NeZero n] in
lemma solveFive (h : ¬5 ∣ n) (w : ZMod n) : ∃ t, 5*t=w := by
  have cp : Nat.Coprime 5 n := (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr h
  have h5 : IsUnit (5 : ZMod n) := by simpa using (ZMod.isUnit_iff_coprime 5 n).mpr cp
  exact ⟨5⁻¹*w,by rw [← mul_assoc,ZMod.mul_inv_of_unit _ h5,one_mul]⟩

omit [NeZero n] in
lemma topOdd (hn : 10 ≤ n) (ho : n%2 = 1) (h5 : ¬5 ∣ n) :
    ∃ X : ChargeSpectrum (ZMod n), WithTop X ∧ FirstHit X (cut n) := by
  let x := n/2+1
  let y := cut n
  have hx : x = n/2+1 := rfl
  have hy : y = n/2-1 := by simp [y,cut,h5]
  have e : (x : ZMod n)+y = -1 := by
    have H := congrArg (fun i : ℕ => (i : ZMod n)) (show x+y+1=n by omega)
    change ((↑(x+y+1)):ZMod n) = ↑n at H
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_one,ZMod.natCast_self] at H
    exact eq_neg_of_add_eq_zero_left H
  obtain ⟨t,ht⟩ := solveFive h5 (1-(x:ZMod n)-y)
  apply topExample (m:=y) (by omega) ht
  intro j hj
  rw [mul_one]
  constructor
  · intro h
    by_contra ne
    have H := apart (show 3 ≤ y by omega) (show y < x by omega) (by omega : x+y < n)
      (show j < y by omega)
    have d : (x:ZMod n) = ↑y + 2 := by
      rw [show x=y+2 by omega]; push_cast; rfl
    have L : (1:ZMod n) + ↑y - ↑x = (x:ZMod n)+↑y := by rw [e,d]; ring
    rw [L] at h
    tauto
  · rintro rfl; exact .inr (.inl rfl)

omit [NeZero n] in
lemma topEven (hn : 10 ≤ n) (ho : n%2 = 0) (h5 : ¬5 ∣ n) :
    ∃ X : ChargeSpectrum (ZMod n), WithTop X ∧ FirstHit X (cut n) := by
  have hm : cut n = n/2-1 := by simp [cut,h5]
  obtain ⟨t,ht⟩ := solveFive h5 (2-1-(-3):ZMod n)
  apply topExample (by omega) ht
  intro j hj
  have small : 2*j < n := by omega
  have A : (j:ZMod n)*2 = ↑(2*j) := by push_cast; ring
  have B : (-3:ZMod n) = ↑(n-3) := by
    rw [Nat.cast_sub (by omega),ZMod.natCast_self]; push_cast; ring
  have C : (-2:ZMod n) = ↑(n-2) := by
    rw [Nat.cast_sub (by omega),ZMod.natCast_self]; push_cast; ring
  rw [show (2:ZMod n) + -3 - 1 = -2 by ring,
    show (2:ZMod n) - -3 = 5 by ring,show (1:ZMod n) + -3 = -2 by ring,
    show (2:ZMod n)-1 = 1 by ring,A,B,C]
  have u : (↑(2*j):ZMod n) ≠ 1 := by
    rw [← Nat.cast_one (R:=ZMod n)]
    exact distinct small (by omega) (by omega)
  have v : (↑(2*j):ZMod n) ≠ 5 := by
    have := distinct small (show 5 < n by omega) (by omega)
    simpa using this
  have l := distinct small (show n-3 < n by omega) (by omega)
  constructor
  · intro h
    by_contra ne
    have := distinct small (show n-2 < n by omega) (by omega)
    tauto
  · intro e
    exact .inr (.inr (.inl (by rw [show 2*j = n-2 by omega])))

theorem sharp_top (hn : 10 ≤ n) (h5 : ¬ 5 ∣ n) :
    IsGreatest {j : ℕ | ∃ X : ChargeSpectrum (ZMod n), WithTop X ∧ FirstHit X j}
      (n/2 - 1) := by
  rw [show n/2 - 1 = cut n by simp [cut,h5]]
  constructor
  · by_cases h : n%2=0
    · exact topEven hn h h5
    exact topOdd hn (by omega) h5
  · rintro j ⟨X,hX,hj,before⟩
    exact le_of_not_gt fun lt => before _ lt ((upper hn hX.1).mp ⟨j,hj⟩)

end Cut
