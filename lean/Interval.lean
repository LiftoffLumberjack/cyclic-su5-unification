import Shape
namespace Cut
open SuperSymmetry.SU5 SuperSymmetry.SU5.ChargeSpectrum Finset
variable {n k : ℕ} {X : ChargeSpectrum (ZMod n)} {a b x y t g q : ZMod n}

lemma reachDouble (h : Progression X g (g+g)) (k i : ℕ) (hi : i ≤ 2*k) :
    (i : ZMod n)*g ∈ ball X k := by
  induction k generalizing i with
  | zero =>
    have : i = 0 := by omega
    simpa [this] using zero X 0
  | succ k ih =>
    match i with
    | 0 => simpa using zero X (k+1)
    | 1 => simpa using mono (Nat.le_add_left 1 k) (one h.1)
    | i+2 =>
      convert step (ih i (by omega)) h.2.1 using 1
      push_cast
      ring

variable [NeZero n]

lemma coord (hq : q*g = 1) (v : ZMod n) : ((q*v).val : ZMod n)*g = v := by
  rw [ZMod.natCast_zmod_val,mul_right_comm,hq,one_mul]

lemma outside (p : Pair X a b x y t) (l : ℕ)
    (out : ∀ v, bad X v → l < (q*v).val) (_sm : (q*a).val + (q*b).val ≤ l) :
    (q*x).val + l < n + (q*a).val + (q*b).val ∧
    (q*y).val + l < n + (q*a).val + (q*b).val := by
  have m (v) (hv : bad X (a+b-v)) :
      (q*v).val + l < n + (q*a).val + (q*b).val := by
    have lo := out _ hv
    have le := ZMod.val_add_le (q*a) (q*b)
    rw [← mul_add] at le
    have h := congrArg ZMod.val (show q*(a+b-v)+q*v = q*(a+b) by ring)
    by_cases e : (q*(a+b-v)).val + (q*v).val < n
    · rw [ZMod.val_add_of_lt e] at h
      omega
    rw [ZMod.val_add_of_le (by omega)] at h
    omega
  exact ⟨m _ p.dw,m _ p.dv⟩

lemma doubleImpossible (hn : 15 ≤ n) (p : Pair X a b x y t) (s : Safe X (cut n))
    (full : X.Reaches 1) (h : Progression X g (g+g)) : False := by
  obtain ⟨q,hq⟩ := coefficient (a:=g) (fun v hv => by
    rcases h.2.2 v hv with rfl|rfl|rfl
    · exact ⟨0,zero_mul _⟩
    · exact ⟨1,one_mul _⟩
    · exact ⟨2,two_mul _⟩) full
  obtain ⟨hk,hk'⟩ := cut_props (show 10 ≤ n by omega)
  have out (v) (hv : bad X v) : 2*cut n < (q*v).val := by
    by_contra! lo
    exact s hv (by simpa only [coord hq] using reachDouble h _ _ lo)
  have sm (v) (hv : src X v) : (q*v).val ≤ 2 := by
    rcases h.2.2 v hv with rfl|rfl|rfl
    · simp
    · rw [hq,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (show 1 < n by omega)]; omega
    · rw [mul_add,hq]
      have le := ZMod.val_add_le (1 : ZMod n) 1
      rw [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (show 1 < n by omega)] at le
      omega
  have sa := sm _ p.sa
  have sb := sm _ p.sb
  have e := (outside p _ out (by omega)).1
  have := out _ p.dx
  omega

lemma centeredImpossible (hn : 10 ≤ n) (p : Pair X a b x y t) (s : Safe X (cut n))
    (full : X.Reaches 1) (h : Progression X g (-g)) : False := by
  obtain ⟨q,hq⟩ := coefficient (a:=g) (fun v hv => by
    rcases h.2.2 v hv with rfl|rfl|rfl
    · exact ⟨0,zero_mul _⟩
    · exact ⟨1,one_mul _⟩
    · exact ⟨-1,neg_one_mul _⟩) full
  have out (v) (hv : bad X v) : cut n < (q*v).val ∧ (q*v).val + cut n < n := by
    have lo : cut n < (q*v).val := by
      by_contra! lt
      exact s hv (by simpa only [coord hq] using mono lt (times h.1 _))
    refine ⟨lo,?_⟩
    by_contra! le
    have e := mono (show n-(q*v).val ≤ cut n by omega) (times h.2.1 _)
    rw [Nat.cast_sub (ZMod.val_lt _).le,ZMod.natCast_self,zero_sub,neg_mul_neg,coord hq] at e
    exact s hv e
  have xx := out _ p.dx
  have yy := out _ p.dy
  have zz := out _ p.dz
  have := cut_props hn
  rw [mul_add] at zz
  by_cases e : (q*x).val + (q*y).val < n
  · rw [ZMod.val_add_of_lt e] at zz; omega
  rw [ZMod.val_add_of_le (by omega)] at zz
  omega

lemma arithmetic {A B U V : ℕ} (hn : 10 ≤ n) (ha : A ≤ 1) (hb : B ≤ 1)
    (lx : cut n < U) (ly : cut n < V) (ne : U ≠ V)
    (ux : U + cut n < n + A + B) (uy : V + cut n < n + A + B)
    (w : n ≤ U+V → n + cut n < U+V)
    (d : 5 ∣ n → (A+A+B)%5 = (U+V)%5) :
    B=1 ∧ (V+1=U ∨ U+1=V) := by
  obtain ⟨hk,hd⟩ := cut_props hn
  rcases hd with ⟨e,h⟩ | ⟨e,h⟩
  · specialize d e
    by_cases le : U+V < n
    · have alt : U+V+1=n ∨ U+V+2=n := by omega
      have u : (A+A+B)%5 = A+A+B := Nat.mod_eq_of_lt (by omega)
      rcases alt with r|r <;> omega
    specialize w (by omega)
    have small : n = 10 ∨ n = 15 := by omega
    rcases small with rfl | rfl <;> omega
  · omega

lemma lineImpossible (hn : 10 ≤ n) (p : Pair X a b x y t) (s : Safe X (cut n))
    (full : X.Reaches 1) (h : Line X g) : False := by
  obtain ⟨q,hq⟩ := coefficient (a:=g) (fun v hv => by
    rcases h.2 v hv with rfl|rfl
    · exact ⟨0,zero_mul _⟩
    · exact ⟨1,one_mul _⟩) full
  obtain ⟨hk,_⟩ := cut_props hn
  have out (v) (hv : bad X v) : cut n < (q*v).val := by
    by_contra! lo
    exact s hv (by simpa only [coord hq] using mono lo (times h.1 _))
  have sm (v) (hv : src X v) : (q*v).val ≤ 1 := by
    rcases h.2 v hv with rfl|rfl
    · simp
    · rw [hq,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (by omega)]
  have sa := sm _ p.sa
  have sb := sm _ p.sb
  have ⟨ux,uy⟩ := outside p _ out (by omega)
  have diff : (q*x).val ≠ (q*y).val := by
    intro e
    have E := congrArg (fun i : ℕ => (i : ZMod n)*g) e
    rw [coord hq,coord hq] at E
    exact (s.sep (by omega) p).2.2.2.1 E
  have wrap (le : n ≤ (q*x).val + (q*y).val) : n+cut n < (q*x).val+(q*y).val := by
    have L := out _ p.dz
    rw [mul_add,ZMod.val_add_of_le le] at L
    omega
  have div (dv : 5 ∣ n) : ((q*a).val+(q*a).val+(q*b).val)%5 = ((q*x).val+(q*y).val)%5 := by
    let r := ZMod.castHom dv (ZMod 5)
    have H : q*a+q*a+q*b = q*x+q*y+5*(q*t) := by have := p.eq; grind
    have R := congrArg r H
    rw [map_add r (q*x+q*y),map_mul r 5,map_ofNat,show (5:ZMod 5)=0 by decide,zero_mul,add_zero] at R
    change _ ≡ _ [MOD 5]
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [← map_natCast r, ← map_natCast r]
    simp only [Nat.cast_add,ZMod.natCast_zmod_val]
    exact R
  obtain ⟨e,l⟩ := arithmetic hn sa sb (out _ p.dx) (out _ p.dy) diff ux uy wrap div
  have H : (q*(b+y-x)).val ≤ 2 := by
    have E : q*b = 1 := by rw [← ZMod.natCast_zmod_val (q*b),e,Nat.cast_one]
    rw [mul_sub,mul_add,E,← ZMod.natCast_zmod_val (q*y),← ZMod.natCast_zmod_val (q*x)]
    rcases l with l|l
    · rw [← l,Nat.cast_add,Nat.cast_one,add_comm,sub_self,ZMod.val_zero]; omega
    · rw [← l,Nat.cast_add,Nat.cast_one,show (1:ZMod n)+((↑(q*x).val)+1)-↑(q*x).val = ↑(2:ℕ) by push_cast; ring,
        ZMod.val_natCast_of_lt (by omega)]
  have := out _ p.dl
  omega

end Cut
