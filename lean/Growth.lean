import Bound
/-! Elementary expansion in the graph of allowed insertions. -/
namespace Cut
open SuperSymmetry.SU5 SuperSymmetry.SU5.ChargeSpectrum Finset CyclicDelay
variable {n : ℕ} {X : ChargeSpectrum (ZMod n)} {a b : ZMod n} {j k : ℕ}

def ball (X : ChargeSpectrum (ZMod n)) (k : ℕ) := (X.ofYukawaTermsNSum k).toFinset
def src (X : ChargeSpectrum (ZMod n)) (a : ZMod n) := a = 0 ∨ a ∈ X.ofYukawaTerms
def bad (X : ChargeSpectrum (ZMod n)) (a : ZMod n) := a ∈ X.phenoConstrainingChargesSP
def cut (n : ℕ) := n / 2 - 1 - if 5 ∣ n then 1 else 0

lemma zero (X : ChargeSpectrum (ZMod n)) (k : ℕ) : 0 ∈ ball X k := by
  induction k with
  | zero => simp [ball,ofYukawaTermsNSum]
  | succ k ih =>
    simp only [ball,Multiset.mem_toFinset] at *
    rw [ofYukawaTermsNSum, Multiset.mem_add]
    exact .inl ih

lemma step (ha : a ∈ ball X j) (hb : src X b) : a+b ∈ ball X (j+1) := by
  simp only [ball, Multiset.mem_toFinset] at *
  rw [ofYukawaTermsNSum, Multiset.mem_add]
  rcases hb with rfl|h
  · exact .inl (by simpa)
  exact .inr (Multiset.mem_bind.mpr ⟨a,ha,Multiset.mem_map.mpr ⟨b,h,rfl⟩⟩)

lemma mono (h : j ≤ k) : ball X j ⊆ ball X k := by
  induction h with
  | refl => exact Subset.refl _
  | step _ ih =>
    intro a ha
    simpa using step (ih ha) (show src X 0 from .inl rfl)

lemma one (ha : src X a) : a ∈ ball X 1 := by simpa using step (zero X 0) ha

lemma times (h : src X a) (k : ℕ) : (k : ZMod n)*a ∈ ball X k := by
  induction k with
  | zero => simpa using zero X 0
  | succ k ih => simpa [add_mul] using step ih h

lemma hit : X.YukawaGeneratesDangerousAtLevel k ↔ ∃ a ∈ ball X k, bad X a := by
  simp [yukawaGeneratesDangerousAtLevel_iff_toFinset,ne_empty_iff_nonempty,Finset.Nonempty,ball,bad]

lemma stable {B : Finset (ZMod n)} (hz : 0 ∈ B)
    (h : ∀ x ∈ B, ∀ y, src X y → x+y ∈ B) (ha : X.Reaches a) : a ∈ B := by
  obtain ⟨l,hl⟩ := ha
  induction l generalizing a with
  | zero => simp [ofYukawaTermsNSum] at hl; rwa [hl]
  | succ l ih =>
    simp only [ofYukawaTermsNSum, Multiset.mem_add, Multiset.mem_bind, Multiset.mem_map] at hl
    rcases hl with h' | ⟨x,hx,y,hy,rfl⟩
    · exact ih h'
    exact h x (ih hx) y (.inr hy)

def Rich (X : ChargeSpectrum (ZMod n)) :=
  ∃ a b, src X a ∧ src X b ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b

lemma more (hr : Rich X) (hw : X.Reaches a) (miss : a ∉ ball X (j+1)) :
    #(ball X j) + 2 ≤ #(ball X (j+1)) := by
  let B := ball X j
  let C := ball X (j+1)
  have sub : B ⊆ C := mono (by omega)
  have add : ∀ {x y}, x ∈ B → src X y → x+y ∈ C := fun hx hy => step hx hy
  by_contra! h
  have lt : B ⊂ C := ⟨sub,fun c => miss (sub (stable (zero X j)
    (fun _ hx _ hy => c (add hx hy)) hw))⟩
  have he : #(C \ B) = 1 := by
    have := card_sdiff_add_card_eq_card sub
    have := card_lt_card lt
    change #C < #B + 2 at h
    omega
  obtain ⟨w, hW⟩ := card_eq_one.mp he
  have lone (x) : x ∈ C ∧ x ∉ B ↔ x = w := by
    rw [← mem_sdiff,hW,mem_singleton]
  obtain ⟨wc,wb⟩ := (lone w).mpr rfl
  have back (y) (hy : src X y) (ny : y ≠ 0) : w-y ∈ B := by
    by_contra hm
    have inv : B.image (· + y) = B := by
      apply eq_of_subset_of_card_le
      · intro z hz
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
        by_contra hn
        have e := (lone _).mp ⟨add hx hy,hn⟩
        apply hm
        rwa [← e,add_sub_cancel_right]
      · rw [card_image_of_injective _ (add_left_injective y)]
    have p : ∀ z, z ∈ C → z+y ∈ C := by
      intro z hz
      have inv' {r} (h : r ∈ B) : r+y ∈ B := inv ▸ mem_image_of_mem (f := (· + y)) h
      simp only [C,ball,Multiset.mem_toFinset,ofYukawaTermsNSum,Multiset.mem_add,
        Multiset.mem_bind,Multiset.mem_map] at hz
      rcases hz with h'|⟨r,hr,t,ht,rfl⟩
      · exact sub (inv' (Multiset.mem_toFinset.mpr h'))
      rw [add_right_comm]
      exact add (inv' (Multiset.mem_toFinset.mpr hr)) (.inr ht)
    have inB : w+y ∈ B := by
      by_contra hn
      exact ny (add_left_cancel (((lone _).mp ⟨p w wc,hn⟩).trans (add_zero w).symm))
    rw [← inv] at inB
    obtain ⟨z,hz,e⟩ := mem_image.mp inB
    exact wb (add_right_cancel e ▸ hz)
  apply miss
  apply stable (zero X (j+1)) _ hw
  intro z hz y hy
  by_cases hzb : z ∈ B
  · exact add hzb hy
  have ez := (lone _).mp ⟨hz,hzb⟩
  subst z
  by_cases ny : y = 0
  · simpa [ny]
  obtain ⟨u,v,hu,hv,nu,nv,ne⟩ := hr
  obtain ⟨t,ht,nt,ty⟩ : ∃ t, src X t ∧ t ≠ 0 ∧ t ≠ y := by
    by_cases e : u = y
    · exact ⟨v,hv,nv,by grind⟩
    exact ⟨u,hu,nu,e⟩
  have l : w-t+y ∈ B := by
    by_contra hn
    have e := (lone _).mp ⟨add (back t ht nt) hy,hn⟩
    exact ty (by grind)
  simpa [sub_add_eq_add_sub] using add l ht

lemma grow (hr : Rich X) (hw : X.Reaches a) (hm : a ∉ ball X k) (h : j ≤ k) :
    #(ball X j) + 2*(k-j) ≤ #(ball X k) := by
  induction h with
  | refl => simp
  | @step i hi ih =>
    have t := more hr hw hm
    have := ih (fun he => hm (mono (Nat.le_succ i) he))
    change #(ball X j) + 2*(i+1-j) ≤ #(ball X (i+1))
    omega

end Cut
