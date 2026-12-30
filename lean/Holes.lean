import Growth
namespace Cut
open SuperSymmetry.SU5 SuperSymmetry.SU5.ChargeSpectrum Finset CyclicDelay
variable {n : ℕ} {X : ChargeSpectrum (ZMod n)} {a b x y t d u f : ZMod n} {k : ℕ}

structure Pair (X : ChargeSpectrum (ZMod n)) (a b x y t : ZMod n) : Prop where
  sa : src X a
  sb : src X b
  dx : bad X x
  dy : bad X y
  dz : bad X (x+y)
  dw : bad X (a+b-x)
  dv : bad X (a+b-y)
  dl : bad X (b+y-x)
  eq : 5*t = a+a+b-x-y

lemma pair (h : single d u f t ⊆ X) : Pair X (-u+t+t) (d+f+t) (d-u) (f-u) t := by
  have H := ofYukawaTerms_subset_of_subset h
  have D := phenoConstrainingChargesSP_mono h
  constructor
  · exact .inr (H ((single_sources ..).mpr (.inl rfl)))
  · exact .inr (H ((single_sources ..).mpr (.inr rfl)))
  all_goals first | ring1 | (apply D; rw [single_targets]; grind)

lemma choosePair (hc : X.IsComplete) : ∃ a b x y t, Pair X a b x y t := by
  rcases X with ⟨(_|d), (_|u), F, T⟩
  all_goals simp [IsComplete] at hc
  obtain ⟨⟨f,hf⟩,⟨t,ht⟩⟩ := hc
  exact ⟨_,_,_,_,_, pair (d:=d) (u:=u) (f:=f) (t:=t) (by simp [ChargeSpectrum.subset_def,single,hf,ht])⟩

def Safe (X : ChargeSpectrum (ZMod n)) (k : ℕ) := ∀ ⦃w⦄, bad X w → w ∉ ball X k
lemma Safe.sep (h : Safe X k) (hk : 2 ≤ k) (p : Pair X a b x y t) :
    x ≠ 0 ∧ y ≠ 0 ∧ x+y ≠ 0 ∧ x ≠ y ∧ a+b ≠ x+y := by
  have nz {w} (hw : bad X w) : w ≠ 0 := by
    intro e
    exact h hw (e ▸ zero X k)
  refine ⟨nz p.dx,nz p.dy,nz p.dz,?_,?_⟩
  · intro e
    exact h p.dl (by rw [e,add_sub_cancel_right]; exact mono (by omega) (one p.sb))
  · intro e
    exact h p.dz (e ▸ mono hk (step (one p.sa) p.sb))

def Triple (x y w : ZMod n) := w = x ∨ w = y ∨ w = x+y
lemma forced {s : ZMod n} (h : x ≠ y) (hs : s ≠ x+y)
    (hx : Triple x y (s-x)) (hy : Triple x y (s-y)) :
    (s = x+x ∧ (x+x = y+y ∨ x = y+y)) ∨ (s = y+y ∧ y = x+x) := by
  unfold Triple at *
  grind

lemma oneSide (p : Pair X a b x y t) (h : Safe X k) (hk : 2 ≤ k)
    (cover : ∀ w, bad X w → Triple x y w) : a = 0 ∨ b = 0 := by
  obtain ⟨_,_,_,hne,hs⟩ := h.sep hk p
  have H := forced hne hs (cover _ p.dw) (cover _ p.dv)
  have L := cover _ p.dl
  have bx : b ≠ x := fun e => h p.dx (e ▸ mono (by omega) (one p.sb))
  have by' : b ≠ y := fun e => h p.dy (e ▸ mono (by omega) (one p.sb))
  have bz : b ≠ x+y := fun e => h p.dz (e ▸ mono (by omega) (one p.sb))
  unfold Triple at L
  grind

lemma uniqueS {s r : ZMod n} (h : x ≠ y) (hz : x+y ≠ 0)
    (hs : s ≠ x+y) (hr : r ≠ x+y)
    (hx : Triple x y (s-x)) (hy : Triple x y (s-y))
    (hx' : Triple x y (r-x)) (hy' : Triple x y (r-y)) : s=r := by
  have := forced h hs hx hy
  have := forced h hr hx' hy'
  grind

lemma uniqueY {y' s : ZMod n} (hz : x+y ≠ 0) (_hx : x ≠ 0) (_hy : y ≠ 0) (hne : x ≠ y)
    (hs : s ≠ x+y) (hxy : s ≠ y)
    (w : Triple x y (s-x)) (v : Triple x y (s-y))
    (nx2 : s+(y'-y) ≠ x) (w' : Triple x y (s+(y'-y)-x))
    (e : Triple x y y') (_e' : Triple x y (x+y')) (ne : x ≠ y') : y' = y := by
  have := forced hne hs w v
  unfold Triple at w' e _e'
  grind

variable [NeZero n]
lemma three (hc : X.IsComplete) (h : Safe X k) (hk : 2 ≤ k) :
    3 ≤ #((ball X k)ᶜ) := by
  obtain ⟨a,b,x,y,t,p⟩ := choosePair hc
  obtain ⟨nx,ny,_,ne,_⟩ := h.sep hk p
  have c : #({x,y,x+y} : Finset _) = 3 :=
    card_eq_three.mpr ⟨_,_,_,ne,by grind,by grind,rfl⟩
  rw [← c]
  exact card_le_card (by simp [insert_subset_iff,h p.dx,h p.dy,h p.dz])

lemma four (hc : X.IsComplete) (h : Safe X k) (hk : 2 ≤ k) (hr : Rich X) :
    4 ≤ #((ball X k)ᶜ) := by
  by_contra! small
  rcases X with ⟨(_|d), (_|u), F, T⟩
  all_goals simp [IsComplete] at hc
  let X : ChargeSpectrum (ZMod n) := ⟨some d,some u,F,T⟩
  obtain ⟨⟨f,hf⟩,⟨t,ht⟩⟩ := hc
  have sub {i j} (hi : i ∈ F) (hj : j ∈ T) : single d u i j ⊆ X := by
    simp [X,ChargeSpectrum.subset_def,single,hi,hj]
  let x := d-u
  let y := f-u
  let a := -u+t+t
  let b := d+f+t
  have p : Pair X a b x y t := pair (sub hf ht)
  obtain ⟨nx,ny,nz,ne,ns⟩ := h.sep hk p
  have c : #({x,y,x+y} : Finset _) = 3 :=
    card_eq_three.mpr ⟨_,_,_,ne,by grind,by grind,rfl⟩
  have eq : ({x,y,x+y} : Finset _) = (ball X k)ᶜ :=
    eq_of_subset_of_card_le (by simp only [insert_subset_iff,singleton_subset_iff,mem_compl]; exact ⟨h p.dx,h p.dy,h p.dz⟩)
      (by rw [c]; exact Nat.le_of_lt_succ small)
  have cover : ∀ w, bad X w → Triple x y w := by
    intro w hw
    have hw' : w ∈ (ball X k)ᶜ := mem_compl.mpr (h hw)
    rwa [← eq,mem_insert,mem_insert,mem_singleton] at hw'
  have tt : T = {t} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨ht,?_⟩
    intro v hv
    let r := a+(d+f+v)
    have bv := (pair (sub hf hv)).sb
    have nrv : r ≠ x+y := by
      intro e
      apply h p.dz
      rw [← e]
      exact mono hk (step (one p.sa) bv)
    have r1 : bad X (r-x) := by
      simp [bad,X,phenoConstrainingChargesSP,ofPotentialTerm',Multiset.mem_map]
      exact .inr (.inr ⟨f,t,t,v,⟨hf,ht,ht,hv⟩,by dsimp [r,a,x]; ring⟩)
    have r2 : bad X (r-y) := by
      simp [bad,X,phenoConstrainingChargesSP,ofPotentialTerm',Multiset.mem_map]
      exact .inr (.inl (.inl (.inr ⟨t,t,v,⟨ht,ht,hv⟩,by dsimp [r,a,y]; ring⟩)))
    have le := uniqueS ne nz ns nrv (cover _ p.dw) (cover _ p.dv) (cover _ r1) (cover _ r2)
    dsimp [b,r] at le
    grind
  have ff : F = {f} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨hf,?_⟩
    intro g hg
    have q := pair (sub hg ht)
    have ng := (h.sep hk q).2.2.2.1
    have sy : a+b ≠ y := fun e => h p.dy (e ▸ mono hk (step (one p.sa) p.sb))
    have w' : bad X (a+b+(g-u-y)-x) := by
      rw [show a+b+(g-u-y)-x = -u+t+t+(d+g+t)-(d-u) by dsimp [a,b,x,y]; ring]
      exact q.dw
    have le := uniqueY nz nx ny ne ns sy (cover _ p.dw) (cover _ p.dv)
      (fun e => h w' (by rw [e,sub_self]; exact zero _ _)) (cover _ w') (cover _ q.dy) (cover _ q.dz) ng
    exact sub_left_injective le
  have ab := oneSide p h hk cover
  change Rich X at hr
  dsimp [X] at hr
  rw [ff,tt] at hr
  change Rich (single d u f t) at hr
  unfold Rich src at hr
  simp only [single_sources] at hr
  dsimp [a,b] at ab
  grind

end Cut
