import Holes

namespace Cut
open SuperSymmetry.SU5 SuperSymmetry.SU5.ChargeSpectrum Finset
variable {n k : ℕ} {X : ChargeSpectrum (ZMod n)} {a b w : ZMod n}

def Line (X : ChargeSpectrum (ZMod n)) (a : ZMod n) :=
  src X a ∧ ∀ v, src X v → v = 0 ∨ v = a
def Progression (X : ChargeSpectrum (ZMod n)) (a b : ZMod n) :=
  src X a ∧ src X b ∧ ∀ v, src X v → v = 0 ∨ v = a ∨ v = b

lemma narrow (nr : ¬ Rich X) : ∃ a, Line X a := by
  by_cases e : ∃ a, src X a ∧ a ≠ 0
  · obtain ⟨a,h,ne⟩ := e
    refine ⟨a,h,fun b hb => ?_⟩
    by_contra! hn
    exact nr ⟨b,a,hb,h,hn.1,ne,hn.2⟩
  push Not at e
  exact ⟨0,.inl rfl,fun b hb => .inl (e b hb)⟩

lemma atZero : #(ball X 0) = 1 := by simp [ball,ofYukawaTermsNSum]

lemma cut_props (hn : 10 ≤ n) : 3 ≤ cut n ∧
    (5 ∣ n ∧ cut n = n/2 - 2 ∨ ¬ 5 ∣ n ∧ cut n = n/2 - 1) := by
  unfold cut
  split <;> omega

variable [NeZero n]

omit [NeZero n] in
lemma oddDouble (ho : n%2 = 1) (he : a+a = b+b) : a = b := by
  have cop : Nat.Coprime 2 n := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have hu := (ZMod.isUnit_iff_coprime 2 n).mpr cop
  exact hu.mul_right_inj.mp (by simpa [two_mul])

omit [NeZero n] in
lemma collision (ho : n%2 = 1) (ha : src X a) (hb : src X b)
    (na : a ≠ 0) (nb : b ≠ 0) (ne : a ≠ b)
    (few : #(ball X 2) ≤ 5) : a+a=b ∨ b+b=a ∨ b = -a := by
  by_contra! no
  have aa : a+a ≠ 0 := fun e => na (oddDouble ho (by simpa using e))
  have bb : b+b ≠ 0 := fun e => nb (oddDouble ho (by simpa using e))
  have ab : a+a ≠ b+b := fun e => ne (oddDouble ho e)
  let C : Finset (ZMod n) := {0,a,b,a+a,a+b,b+b}
  have c : #C = 6 := by
    unfold C
    rw [card_insert_of_notMem,card_insert_of_notMem,card_insert_of_notMem,
        card_insert_of_notMem,card_insert_of_notMem,card_singleton]
    all_goals simp only [mem_insert,mem_singleton]; grind
  have sub : C ⊆ ball X 2 := by
    simp only [C,insert_subset_iff,singleton_subset_iff]
    exact ⟨zero _ _,mono (by decide) (one ha),mono (by decide) (one hb),
      step (one ha) ha,step (one ha) hb,step (one hb) hb⟩
  have := card_le_card sub
  omega

lemma shape (hc : X.IsComplete) (hn : 10 ≤ n) (h : Safe X (cut n))
    (hw : X.Reaches w) (hm : w ∉ ball X (cut n)) (hr : Rich X) :
    5 ∣ n ∧ n%2=1 ∧ ∃ a, Progression X a (a+a) ∨ Progression X a (-a) := by
  obtain ⟨hk,hd⟩ := cut_props hn
  have miss := four hc h (by omega) hr
  rw [card_compl,ZMod.card] at miss
  have g := grow hr hw hm (Nat.zero_le _)
  rw [atZero] at g
  refine ⟨by omega,by omega,?_⟩
  have g1 := grow hr hw hm (show 1 ≤ cut n by omega)
  have g2 := grow hr hw hm (show 2 ≤ cut n by omega)
  obtain ⟨a,b,ha,hb,na,nb,ne⟩ := hr
  have c : #({0,a,b} : Finset _) = 3 := card_eq_three.mpr ⟨_,_,_,na.symm,nb.symm,ne,rfl⟩
  have e : ({0,a,b} : Finset _) = ball X 1 := by
    apply eq_of_subset_of_card_le
    · simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨zero X 1,one ha,one hb⟩
    omega
  have all (v) (hv : src X v) : v = 0 ∨ v = a ∨ v = b := by
    have := one hv
    rwa [← e,mem_insert,mem_insert,mem_singleton] at this
  rcases collision (by omega) ha hb na nb ne (by omega) with r | r | r
  · exact ⟨a,.inl (by rw [r]; exact ⟨ha,hb,all⟩)⟩
  · refine ⟨b,.inl ?_⟩
    rw [r]
    exact ⟨hb,ha,fun v hv => by have := all v hv; tauto⟩
  · exact ⟨a,.inr (by rw [← r]; exact ⟨ha,hb,all⟩)⟩

lemma fullOfRich (hn : 10 ≤ n) (hw : X.Reaches w) (hm : w ∉ ball X (cut n))
    (hr : Rich X) : X.Reaches 1 := by
  by_contra hh
  have g := grow hr hw hm (Nat.zero_le _)
  rw [atZero] at g
  let B := ball X (cut n)
  have dis : B.image (·+1) ⊆ Bᶜ := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    rw [mem_compl]
    intro hu'
    have mem {x} (he : x ∈ B) : x ∈ X.reachGroup := ⟨_,Multiset.mem_toFinset.mp he⟩
    have e := X.reachGroup.sub_mem (mem hu') (mem hu)
    rw [add_sub_cancel_left] at e
    exact hh e
  have := card_le_card dis
  rw [card_image_of_injective _ (add_left_injective _),card_compl,ZMod.card] at this
  obtain ⟨_,hd⟩ := cut_props hn
  unfold B at this
  omega

lemma coefficient (ha : ∀ v, src X v → ∃ c : ZMod n, c*a=v) (hw : X.Reaches w) :
    ∃ c : ZMod n, c*a=w := by
  let B : Finset (ZMod n) := univ.filter (fun v => ∃ c, c*a=v)
  have incl : w ∈ B := by
    apply stable (X:=X) _ _ hw
    · exact mem_filter.mpr ⟨mem_univ _,0,zero_mul _⟩
    intro v hv y hy
    obtain ⟨c,rfl⟩ := (mem_filter.mp hv).2
    obtain ⟨r,rfl⟩ := ha _ hy
    exact mem_filter.mpr ⟨mem_univ _,c+r,add_mul ..⟩
  exact (mem_filter.mp incl).2

end Cut
