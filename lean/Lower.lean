import Upper

/-! A sharp witness at every order, with both direct Kähler terms forbidden. -/
namespace Cut
open SuperSymmetry.SU5 SuperSymmetry.SU5.ChargeSpectrum Finset CyclicDelay

variable {n : ℕ}

lemma parameter (hn : 10 ≤ n) :
    ∃ (x : ℕ) (t : ZMod n), cut n < x ∧ x+cut n < n ∧
      5*t = 2-(x : ZMod n)-(cut n : ZMod n) := by
  by_cases h : 5 ∣ n
  · have c : cut n = n/2-2 := by unfold cut; simp only [ite_eq_left h]; omega
    refine ⟨n-n/2-1,1,by omega,by omega,?_⟩
    have s : n-n/2-1+cut n+3=n := by omega
    have es := congrArg (fun j : ℕ => (j : ZMod n)) s
    change (↑(n-n/2-1+cut n+3) : ZMod n) = ↑n at es
    rw [Nat.cast_add,Nat.cast_add,ZMod.natCast_self] at es
    push_cast at es ⊢
    grind
  · have c : cut n = n/2-1 := by simp [cut,h]
    have h5 : IsUnit (5 : ZMod n) := by
      have cp : Nat.Coprime 5 n := (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr h
      simpa using (ZMod.isUnit_iff_coprime 5 n).mpr cp
    refine ⟨n/2,(5 : ZMod n)⁻¹ * (2-↑(n/2)-↑(cut n)),by omega,by omega,?_⟩
    rw [← mul_assoc,ZMod.mul_inv_of_unit _ h5,one_mul]

lemma distinct {i j : ℕ} (hi : i < n) (hj : j < n) (hne : i ≠ j) :
    (i : ZMod n) ≠ ↑j := by
  intro e
  have E := congrArg ZMod.val e
  rw [ZMod.val_natCast_of_lt hi,ZMod.val_natCast_of_lt hj] at E
  exact hne E

lemma apart {x y j : ℕ} (hy : 3 ≤ y) (hx : y < x) (hl : x+y < n) (hj : j < y) :
    (j : ZMod n) ≠ ↑x ∧ (j : ZMod n) ≠ ↑y ∧ (j : ZMod n) ≠ ↑x+↑y ∧
    (j : ZMod n) ≠ 1-↑x ∧ (j : ZMod n) ≠ 1-↑y ∧ (j : ZMod n) ≠ ↑y-↑x := by
  have jx : (↑j : ZMod n) + ↑x ≠ 1 := by
    rw [← Nat.cast_add,← Nat.cast_one (R:=ZMod n)]
    apply distinct <;> omega
  have jy : (↑j : ZMod n) + ↑y ≠ 1 := by
    rw [← Nat.cast_add,← Nat.cast_one (R:=ZMod n)]
    apply distinct <;> omega
  have jxy : (↑j : ZMod n) + ↑x ≠ ↑y := by
    rw [← Nat.cast_add]
    apply distinct <;> omega
  rw [← Nat.cast_add]
  exact ⟨distinct (by omega) (by omega) (by omega),distinct (by omega) (by omega) (by omega),
    distinct (by omega) (by omega) (by omega),fun e => jx (eq_sub_iff_add_eq.mp e),
    fun e => jy (eq_sub_iff_add_eq.mp e),fun e => jxy (eq_sub_iff_add_eq.mp e)⟩

lemma exampleAt {x y : ℕ} {t : ZMod n} (hy : 3 ≤ y) (hx : y < x) (hl : x+y < n)
    (eq : 5*t = 2-(x : ZMod n)-(y : ZMod n)) :
    ∃ X : ChargeSpectrum (ZMod n), X.IsComplete ∧ ¬ X.IsPhenoConstrained ∧
      ∀ k, X.YukawaGeneratesDangerousAtLevel k ↔ y ≤ k := by
  let u := t+t-1
  let d := u+(x : ZMod n)
  let f := u+(y : ZMod n)
  let X := single d u f t
  have top : -u+t+t = 1 := by dsimp [u]; ring
  have bot : d+f+t = 0 := by dsimp [d,f,u]; grind
  have source (v) : v ∈ X.ofYukawaTerms ↔ v = 0 ∨ v = 1 := by
    rw [single_sources,top,bot,or_comm]
  have test (j : ℕ) : (j : ZMod n) ∈ X.phenoConstrainingChargesSP ↔
      (j : ZMod n) = ↑x ∨ (j : ZMod n) = ↑y ∨ (j : ZMod n) = ↑y-↑x ∨
      (j : ZMod n) = 1-↑y ∨ (j : ZMod n) = ↑x+↑y ∨ (j : ZMod n) = 1-↑x := by
    rw [single_targets]
    dsimp [d,f] at *
    grind
  have exclude (j : ℕ) (hj : j < y) : (j : ZMod n) ∉ X.phenoConstrainingChargesSP := by
    rw [test]
    have := apart hy hx hl hj
    tauto
  refine ⟨X,by simp [X,single,IsComplete],?_,?_⟩
  · rw [single_direct]
    have nz := exclude 0 (by omega)
    rw [Nat.cast_zero] at nz
    have neq := apart hy hx hl (j:=0) (by omega)
    rw [Nat.cast_zero] at neq
    change (0:ZMod n) ∉ (single d u f t).phenoConstrainingChargesSP at nz
    dsimp [f,d] at bot ⊢
    grind
  intro k
  simp only [danger_steps X 1 source,nsmul_eq_mul,mul_one]
  constructor
  · rintro ⟨j,hj,hit⟩
    by_contra! lt
    exact exclude j (by omega) hit
  · intro le
    exact ⟨y,le,(test y).mpr (.inr (.inl rfl))⟩

theorem attain (hn : 10 ≤ n) :
    ∃ X : ChargeSpectrum (ZMod n), X.IsComplete ∧ ¬ X.IsPhenoConstrained ∧
      ∀ k, X.YukawaGeneratesDangerousAtLevel k ↔ cut n ≤ k := by
  obtain ⟨x,t,hx,hl,e⟩ := parameter hn
  exact exampleAt (cut_props hn).1 hx hl e
end Cut
