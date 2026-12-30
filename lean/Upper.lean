import Interval
/-! The exceptional index-two case and the global upper bound. -/
namespace Cut
open SuperSymmetry.SU5 SuperSymmetry.SU5.ChargeSpectrum Finset
variable {n k : ℕ} {X : ChargeSpectrum (ZMod n)} {a b x y t g w : ZMod n}

lemma lineRep (h : Line X g) (hw : w ∈ ball X k) :
    ∃ j ≤ k, (j : ZMod n)*g = w := by
  induction k generalizing w with
  | zero =>
    simp [ball,ofYukawaTermsNSum] at hw
    exact ⟨0,le_rfl,by simp [hw]⟩
  | succ k ih =>
    simp only [ball,Multiset.mem_toFinset,ofYukawaTermsNSum,Multiset.mem_add,
      Multiset.mem_bind,Multiset.mem_map] at hw
    rcases hw with hw|⟨v,hv,r,hr,rfl⟩
    · obtain ⟨j,hj,e⟩ := ih (Multiset.mem_toFinset.mpr hw)
      exact ⟨j,by omega,e⟩
    obtain ⟨j,hj,e⟩ := ih (Multiset.mem_toFinset.mpr hv)
    rcases h.2 _ (.inr hr) with rfl | rfl
    · exact ⟨j,by omega,by simp [e]⟩
    exact ⟨j+1,by omega,by simp [add_mul,e]⟩

variable [NeZero n]
lemma indexTwo (hn : 10 ≤ n) (hw : X.Reaches w) (hm : w ∉ ball X (cut n))
    (nf : ¬ X.Reaches 1) : X.yukawaGCD = 2 ∧ 2 ∣ n ∧ 5 ∣ n := by
  have dv : X.yukawaGCD ∣ n := Nat.gcd_dvd_left _ _
  have pos := Nat.pos_of_dvd_of_pos dv (NeZero.pos n)
  have ne : X.yukawaGCD ≠ 1 := by
    intro e
    have H := X.index_mem
    rw [e,Nat.cast_one] at H
    exact nf H
  have d : cut n < n / X.yukawaGCD - 1 := by
    by_contra! le
    exact hm (Multiset.mem_toFinset.mpr ((X.reaches_iff_bound le w).mp hw))
  have h := cut_props hn
  have e : X.yukawaGCD = 2 := by
    by_contra neg
    have := Nat.div_le_div_left (a:=n) (show 3 ≤ X.yukawaGCD by omega) (by decide : 0 < 3)
    omega
  rw [e] at d dv
  exact ⟨e,dv,by omega⟩

lemma properImpossible (hn : 10 ≤ n) (p : Pair X a b x y t) (s : Safe X (cut n))
    (idx : X.yukawaGCD = 2) (ev : 2 ∣ n) (fv : 5 ∣ n) (h : Line X g) : False := by
  let r := ZMod.castHom ev (ZMod 2)
  let m := ZMod.castHom fv (ZMod 5)
  have reach (v) : X.Reaches v ↔ r v = 0 := X.reaches_iff ev idx v
  have rg := (reach g).mp ⟨1,Multiset.mem_toFinset.mp (one h.1)⟩
  have d : 2 ∣ g.val := (reduce_zero ev g).mp rg
  have kill : ((n/2 : ℕ) : ZMod n)*g = 0 := by
    rw [← ZMod.natCast_zmod_val g,← Nat.cast_mul,ZMod.natCast_eq_zero_iff]
    obtain ⟨i,hi⟩ := d
    rw [hi,← mul_assoc,Nat.div_mul_cancel ev]
    exact dvd_mul_right _ _
  have ng : m g ≠ 0 := by
    have H : X.Reaches 2 := (reach _).mpr (by rw [map_ofNat]; decide)
    obtain ⟨c,e⟩ := coefficient (a:=g) (fun v hv => by
      rcases h.2 _ hv with rfl|rfl
      · exact ⟨0,zero_mul _⟩
      · exact ⟨1,one_mul _⟩) H
    intro z
    have E := congrArg m e
    rw [map_mul,z,mul_zero,map_ofNat] at E
    exact (by decide : (0:ZMod 5) ≠ 2) E
  have only (v) (hv : bad X v) (rv : r v = 0) : v = -g := by
    have D := (X.reaches_iff_bound (k:=n/2-1) (by rw [idx]) v).mp ((reach _).mpr rv)
    obtain ⟨j,hj,e⟩ := lineRep h (Multiset.mem_toFinset.mpr D)
    have gt : cut n < j := by
      by_contra! le
      exact s hv (e ▸ mono le (times h.1 _))
    have l : j+1 = n/2 := by unfold cut at gt; simp only [ite_eq_left fv] at gt; omega
    rw [← l,Nat.cast_add,Nat.cast_one,add_mul,one_mul,e] at kill
    exact eq_neg_of_add_eq_zero_left kill
  have va := h.2 a p.sa
  have vb := h.2 b p.sb
  have ma : m a = 0 ∨ m a = m g := by rcases va with rfl|rfl <;> simp
  have mb : m b = 0 ∨ m b = m g := by rcases vb with rfl|rfl <;> simp
  have rs : r (a+b) = 0 := by
    rcases va with rfl|rfl <;> rcases vb with rfl|rfl <;> simp [rg]
  have outside (v) (hv : bad X v) (hu : bad X (a+b-v)) : r v ≠ 0 := by
    intro e
    have f := only v hv e
    have F := only _ hu (by rw [map_sub,rs,e,sub_zero])
    rw [f] at F
    have M := congrArg m F
    rw [map_sub,map_add,map_neg] at M
    exact (by decide : ∀ i j l : ZMod 5, l ≠ 0 → (i = 0 ∨ i = l) →
      (j = 0 ∨ j = l) → i+j- -l ≠ -l) _ _ _ ng ma mb M
  have z := only (x+y) p.dz (by
    rw [map_add]
    exact (by decide : ∀ i j : ZMod 2, i ≠ 0 → j ≠ 0 → i+j=0)
      _ _ (outside x p.dx p.dw) (outside y p.dy p.dv))
  have eq : 5*t = a+a+b+g := by have := p.eq; grind
  have M := congrArg m eq
  simp only [map_add,map_mul,map_ofNat,show (5:ZMod 5)=0 by decide,zero_mul] at M
  exact (by decide : ∀ i j l : ZMod 5, l ≠ 0 → (i = 0 ∨ i = l) →
    (j = 0 ∨ j = l) → 0 ≠ i+i+j+l) _ _ _ ng ma mb M

/-- A first hit beyond the claimed optimum is impossible. -/
theorem upper (hn : 10 ≤ n) (hc : X.IsComplete) :
    (∃ j, X.YukawaGeneratesDangerousAtLevel j) ↔
      X.YukawaGeneratesDangerousAtLevel (cut n) := by
  refine ⟨?_,fun e => ⟨_,e⟩⟩
  rintro ⟨j,hj⟩
  obtain ⟨w,hw,bw⟩ := hit.mp hj
  have rw' : X.Reaches w := ⟨j,Multiset.mem_toFinset.mp hw⟩
  by_contra no
  have s : Safe X (cut n) := fun v hv m => no (hit.mpr ⟨v,m,hv⟩)
  have miss := s bw
  obtain ⟨a,b,x,y,t,p⟩ := choosePair hc
  by_cases hr : Rich X
  · have full := fullOfRich hn rw' miss hr
    obtain ⟨hd,ho,g,r|r⟩ := shape hc hn s rw' miss hr
    · exact doubleImpossible (by omega) p s full r
    · exact centeredImpossible hn p s full r
  obtain ⟨g,hg⟩ := narrow hr
  by_cases full : X.Reaches 1
  · exact lineImpossible hn p s full hg
  obtain ⟨idx,ev,fv⟩ := indexTwo hn rw' miss full
  exact properImpossible hn p s idx ev fv hg

end Cut
