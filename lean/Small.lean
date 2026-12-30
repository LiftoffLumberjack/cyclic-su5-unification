import Delay
import Partition

/-!
# Equality of the depth-four and all-order sets below order twelve

The kernel checks only singleton tests at orders one through eleven. Every
Yukawa charge on a surviving singleton vanishes, except at order eight where
the charge four is also possible. A mixed top charge differs from a diagonal
one by a difference of two bottom charges, so every sum stabilizes by depth one.
-/
namespace CyclicDelay.Small
open SuperSymmetry.SU5
open SuperSymmetry.SU5.ChargeSpectrum

variable {n : ℕ}

def ok (d u f t : (ZMod n)) (r : (ZMod n)) : Prop :=
  r ≠ d-u ∧ r ≠ -u+f ∧ r ≠ f+f+t ∧ r ≠ d+t+t+t ∧ r ≠ d-u-u+f ∧ r ≠ f+t+t+t

instance (d u f t r : (ZMod n)) : Decidable (ok d u f t r) := by unfold ok; infer_instance

def four (p : (ZMod n) → Prop) (a b : (ZMod n)) : Prop :=
  p 0 ∧ p a ∧ p b ∧ p (a+a) ∧ p (a+b) ∧ p (b+b) ∧
  p (a+a+a) ∧ p (a+a+b) ∧ p (a+b+b) ∧ p (b+b+b) ∧
  p (a+a+a+a) ∧ p (a+a+a+b) ∧ p (a+a+b+b) ∧ p (a+b+b+b) ∧ p (b+b+b+b)

instance (p : (ZMod n) → Prop) [DecidablePred p] (a b : (ZMod n)) : Decidable (four p a b) := by
  unfold four; infer_instance

def check (d u f t : (ZMod n)) := four (ok d u f t) (-u+t+t) (d+f+t)
instance (d u f t : (ZMod n)) : Decidable (check d u f t) := by unfold check; infer_instance

private theorem addStep {x : ChargeSpectrum (ZMod n)} {k : ℕ} {r a : (ZMod n)}
    (h : r ∈ x.ofYukawaTermsNSum k) (ha : a ∈ x.ofYukawaTerms) :
    r+a ∈ x.ofYukawaTermsNSum (k+1) := by
  rw [ofYukawaTermsNSum, Multiset.mem_add]
  exact Or.inr (Multiset.mem_bind.mpr ⟨r, h, Multiset.mem_map.mpr ⟨a, ha, rfl⟩⟩)

private theorem four_ok {x : ChargeSpectrum (ZMod n)} {a b : (ZMod n)} {d u f t : (ZMod n)}
    (inc : single d u f t ⊆ x) (h4 : ¬ x.YukawaGeneratesDangerousAtLevel 4)
    (ha : a ∈ x.ofYukawaTerms) (hb : b ∈ x.ofYukawaTerms) :
    four (ok d u f t) a b := by
  have safe (r : (ZMod n)) {k : ℕ} (h : r ∈ x.ofYukawaTermsNSum k) (hk : k ≤ 4) :
      ok d u f t r := by
    have ht : r ∉ (single d u f t).phenoConstrainingChargesSP := by
      intro hh
      apply h4
      apply yukawaGeneratesDangerousAtLevel_of_le hk
      rw [yukawaGeneratesDangerousAtLevel_iff_toFinset, Finset.ne_empty_iff_nonempty]
      exact ⟨r,Finset.mem_inter.mpr ⟨Multiset.mem_toFinset.mpr h,
        Multiset.mem_toFinset.mpr (phenoConstrainingChargesSP_mono inc hh)⟩⟩
    simpa only [single_targets, not_or, ok, ne_eq] using ht
  have h0 : (0 : (ZMod n)) ∈ x.ofYukawaTermsNSum 0 := by simp [ofYukawaTermsNSum]
  have a1 : a ∈ x.ofYukawaTermsNSum 1 := by simpa using addStep h0 ha
  have b1 : b ∈ x.ofYukawaTermsNSum 1 := by simpa using addStep h0 hb
  have aa := addStep a1 ha
  have ab := addStep a1 hb
  have bb := addStep b1 hb
  have aaa := addStep aa ha
  have aab := addStep aa hb
  have abb := addStep ab hb
  have bbb := addStep bb hb
  exact ⟨safe _ h0 (by decide), safe _ a1 (by decide), safe _ b1 (by decide),
    safe _ aa (by decide), safe _ ab (by decide), safe _ bb (by decide),
    safe _ aaa (by decide), safe _ aab (by decide), safe _ abb (by decide),
    safe _ bbb (by decide), safe _ (addStep aaa ha) (by decide),
    safe _ (addStep aaa hb) (by decide), safe _ (addStep aab hb) (by decide),
    safe _ (addStep abb hb) (by decide), safe _ (addStep bbb hb) (by decide)⟩

private theorem check_single {x : ChargeSpectrum (ZMod n)} {d u f t : (ZMod n)}
    (inc : single d u f t ⊆ x) (h4 : ¬ x.YukawaGeneratesDangerousAtLevel 4) :
    check d u f t := by
  exact four_ok inc h4
    (ofYukawaTerms_subset_of_subset inc ((single_sources d u f t _).mpr (.inl rfl)))
    (ofYukawaTerms_subset_of_subset inc ((single_sources d u f t _).mpr (.inr rfl)))

private theorem inductiveSums (x : ChargeSpectrum (ZMod n)) (c : (ZMod n) → Prop)
    (zero : c 0) (sources : ∀ a ∈ x.ofYukawaTerms, c a)
    (closed : ∀ a b, c a → c b → c (a+b)) (k : ℕ) (r : (ZMod n))
    (h : r ∈ x.ofYukawaTermsNSum k) : c r := by
  induction k generalizing r with
  | zero => simp [ofYukawaTermsNSum] at h; simpa [h]
  | succ k ih =>
    simp only [ofYukawaTermsNSum, Multiset.mem_add, Multiset.mem_bind, Multiset.mem_map] at h
    rcases h with h | ⟨a,ha,b,hb,rfl⟩
    · exact ih r h
    · exact closed _ _ (ih _ ha) (sources b hb)


def classify [NeZero n] (p d : ZMod n) : Prop :=
  ∀ u f t : ZMod n, check d u f t →
    ((-u+t+t = 0 ∨ -u+t+t = p) ∧ (d+f+t = 0 ∨ d+f+t = p))

instance [NeZero n] (p d : ZMod n) : Decidable (classify p d) := by
  unfold classify
  infer_instance

variable [NeZero n]

private theorem short (p : ZMod n) (hp : p + p = 0) (table : ∀ d, classify p d)
    (x : ChargeSpectrum (ZMod n)) (hc : x.IsComplete)
    (h4 : ¬ x.YukawaGeneratesDangerousAtLevel 4)
    (k : ℕ) (r : ZMod n) (h : r ∈ x.ofYukawaTermsNSum k) :
    ∃ j ≤ 1, r ∈ x.ofYukawaTermsNSum j := by
  rcases x with ⟨(_|d), (_|u), F, T⟩
  all_goals simp [IsComplete] at hc
  let x : ChargeSpectrum (ZMod n) := ⟨some d,some u,F,T⟩
  have H {f t : ZMod n} (hf : f ∈ F) (ht : t ∈ T) :
      (-u+t+t = 0 ∨ -u+t+t = p) ∧ (d+f+t = 0 ∨ d+f+t = p) := by
    have sub : single d u f t ⊆ x := by simp [x, ChargeSpectrum.subset_def, single, hf, ht]
    exact table d u f t (check_single sub h4)
  obtain ⟨⟨f,hf⟩,_⟩ := hc
  have plus (a b : ZMod n) (ha : a=0 ∨ a=p) (hb : b=0 ∨ b=p) :
      a+b=0 ∨ a+b=p := by
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp [hp]
  have neg (a : ZMod n) (ha : a=0 ∨ a=p) : -a=0 ∨ -a=p := by
    rcases ha with rfl|rfl
    · simp
    · exact .inr (neg_eq_of_add_eq_zero_left hp)
  have mix (y : ZMod n) (hy : y ∈ x.ofYukawaTerms) : y = 0 ∨ y = p := by
    simp [x,ofYukawaTerms,ofPotentialTerm',Multiset.mem_map] at hy
    rcases hy with ⟨t,v,⟨ht,hv⟩,rfl⟩ | ⟨g,t,⟨hg,ht⟩,rfl⟩
    · have he : -u+t+v = (-u+t+t) + -(d+f+t) + (d+f+v) := by abel
      rw [he]
      exact plus _ _ (plus _ _ (H hf ht).1 (neg _ (H hf ht).2)) (H hf hv).2
    · exact (H hg ht).2
  have h0 : (0 : ZMod n) ∈ x.ofYukawaTermsNSum 0 := by simp [ofYukawaTermsNSum]
  by_cases hz : p ∈ x.ofYukawaTerms
  · have hh := inductiveSums x (fun y => y=0 ∨ y=p) (.inl rfl) mix plus k r h
    rcases hh with rfl|rfl
    · exact ⟨0,by decide,h0⟩
    · exact ⟨1,by decide,by simpa using addStep h0 hz⟩
  · have he := inductiveSums x (· = 0) rfl
      (fun b hb => (mix b hb).resolve_right (by intro eq; apply hz; rwa [← eq]))
      (by intro a b ha hb; simp [ha,hb]) k r h
    exact ⟨0,by decide,by simp [he,ofYukawaTermsNSum]⟩

private theorem small (p : ZMod n) (hp : p + p = 0) (table : ∀ d, classify p d) :
    ZModCharges n = records n Protected := by
  ext x
  rw [mem_four, mem_records]
  constructor
  · rintro ⟨hc,hd,h4⟩
    refine ⟨hc,hd,?_⟩
    intro k hk
    rw [yukawaGeneratesDangerousAtLevel_iff_toFinset, Finset.ne_empty_iff_nonempty] at hk
    obtain ⟨r,hr⟩ := hk
    obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hr
    obtain ⟨j,hj,h⟩ := short p hp table x hc h4 k r (Multiset.mem_toFinset.mp h1)
    apply h4
    apply yukawaGeneratesDangerousAtLevel_of_le (show j ≤ 4 by omega)
    rw [yukawaGeneratesDangerousAtLevel_iff_toFinset,Finset.ne_empty_iff_nonempty]
    exact ⟨r, Finset.mem_inter.mpr ⟨Multiset.mem_toFinset.mpr h, h2⟩⟩
  · rintro ⟨hc,hd,h⟩
    exact ⟨hc,hd,h 4⟩

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

private theorem c1_0 : classify (0 : ZMod 1) 0 := by decide +kernel
private theorem all1 (d:ZMod 1) : classify (0 : ZMod 1) d := by
  have hd : ∀ d : ZMod 1, d = 0 := by decide +kernel
  rcases hd d with rfl
  · exact c1_0
private theorem s1 : ZModCharges 1 = records 1 Protected :=
  small (0 : ZMod 1) (by decide) all1

private theorem c2_0 : classify (0 : ZMod 2) 0 := by decide +kernel
private theorem c2_1 : classify (0 : ZMod 2) 1 := by decide +kernel
private theorem all2 (d:ZMod 2) : classify (0 : ZMod 2) d := by
  have hd : ∀ d : ZMod 2, d = 0 ∨ d = 1 := by decide +kernel
  rcases hd d with rfl|rfl
  · exact c2_0
  · exact c2_1
private theorem s2 : ZModCharges 2 = records 2 Protected :=
  small (0 : ZMod 2) (by decide) all2

private theorem c3_0 : classify (0 : ZMod 3) 0 := by decide +kernel
private theorem c3_1 : classify (0 : ZMod 3) 1 := by decide +kernel
private theorem c3_2 : classify (0 : ZMod 3) 2 := by decide +kernel
private theorem all3 (d:ZMod 3) : classify (0 : ZMod 3) d := by
  have hd : ∀ d : ZMod 3, d = 0 ∨ d = 1 ∨ d = 2 := by decide +kernel
  rcases hd d with rfl|rfl|rfl
  · exact c3_0
  · exact c3_1
  · exact c3_2
private theorem s3 : ZModCharges 3 = records 3 Protected :=
  small (0 : ZMod 3) (by decide) all3

private theorem c4_0 : classify (0 : ZMod 4) 0 := by decide +kernel
private theorem c4_1 : classify (0 : ZMod 4) 1 := by decide +kernel
private theorem c4_2 : classify (0 : ZMod 4) 2 := by decide +kernel
private theorem c4_3 : classify (0 : ZMod 4) 3 := by decide +kernel
private theorem all4 (d:ZMod 4) : classify (0 : ZMod 4) d := by
  have hd : ∀ d : ZMod 4, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by decide +kernel
  rcases hd d with rfl|rfl|rfl|rfl
  · exact c4_0
  · exact c4_1
  · exact c4_2
  · exact c4_3
private theorem s4 : ZModCharges 4 = records 4 Protected :=
  small (0 : ZMod 4) (by decide) all4

private theorem c5_0 : classify (0 : ZMod 5) 0 := by decide +kernel
private theorem c5_1 : classify (0 : ZMod 5) 1 := by decide +kernel
private theorem c5_2 : classify (0 : ZMod 5) 2 := by decide +kernel
private theorem c5_3 : classify (0 : ZMod 5) 3 := by decide +kernel
private theorem c5_4 : classify (0 : ZMod 5) 4 := by decide +kernel
private theorem all5 (d:ZMod 5) : classify (0 : ZMod 5) d := by
  have hd : ∀ d : ZMod 5, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by decide +kernel
  rcases hd d with rfl|rfl|rfl|rfl|rfl
  · exact c5_0
  · exact c5_1
  · exact c5_2
  · exact c5_3
  · exact c5_4
private theorem s5 : ZModCharges 5 = records 5 Protected :=
  small (0 : ZMod 5) (by decide) all5

private theorem c6_0 : classify (0 : ZMod 6) 0 := by decide +kernel
private theorem c6_1 : classify (0 : ZMod 6) 1 := by decide +kernel
private theorem c6_2 : classify (0 : ZMod 6) 2 := by decide +kernel
private theorem c6_3 : classify (0 : ZMod 6) 3 := by decide +kernel
private theorem c6_4 : classify (0 : ZMod 6) 4 := by decide +kernel
private theorem c6_5 : classify (0 : ZMod 6) 5 := by decide +kernel
private theorem all6 (d:ZMod 6) : classify (0 : ZMod 6) d := by
  have hd : ∀ d : ZMod 6, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by decide +kernel
  rcases hd d with rfl|rfl|rfl|rfl|rfl|rfl
  · exact c6_0
  · exact c6_1
  · exact c6_2
  · exact c6_3
  · exact c6_4
  · exact c6_5
private theorem s6 : ZModCharges 6 = records 6 Protected :=
  small (0 : ZMod 6) (by decide) all6

private theorem c7_0 : classify (0 : ZMod 7) 0 := by decide +kernel
private theorem c7_1 : classify (0 : ZMod 7) 1 := by decide +kernel
private theorem c7_2 : classify (0 : ZMod 7) 2 := by decide +kernel
private theorem c7_3 : classify (0 : ZMod 7) 3 := by decide +kernel
private theorem c7_4 : classify (0 : ZMod 7) 4 := by decide +kernel
private theorem c7_5 : classify (0 : ZMod 7) 5 := by decide +kernel
private theorem c7_6 : classify (0 : ZMod 7) 6 := by decide +kernel
private theorem all7 (d:ZMod 7) : classify (0 : ZMod 7) d := by
  have hd : ∀ d : ZMod 7, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by decide +kernel
  rcases hd d with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact c7_0
  · exact c7_1
  · exact c7_2
  · exact c7_3
  · exact c7_4
  · exact c7_5
  · exact c7_6
private theorem s7 : ZModCharges 7 = records 7 Protected :=
  small (0 : ZMod 7) (by decide) all7

private theorem c8_0 : classify (4 : ZMod 8) 0 := by decide +kernel
private theorem c8_1 : classify (4 : ZMod 8) 1 := by decide +kernel
private theorem c8_2 : classify (4 : ZMod 8) 2 := by decide +kernel
private theorem c8_3 : classify (4 : ZMod 8) 3 := by decide +kernel
private theorem c8_4 : classify (4 : ZMod 8) 4 := by decide +kernel
private theorem c8_5 : classify (4 : ZMod 8) 5 := by decide +kernel
private theorem c8_6 : classify (4 : ZMod 8) 6 := by decide +kernel
private theorem c8_7 : classify (4 : ZMod 8) 7 := by decide +kernel
private theorem all8 (d:ZMod 8) : classify (4 : ZMod 8) d := by
  have hd : ∀ d : ZMod 8, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by decide +kernel
  rcases hd d with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact c8_0
  · exact c8_1
  · exact c8_2
  · exact c8_3
  · exact c8_4
  · exact c8_5
  · exact c8_6
  · exact c8_7
private theorem s8 : ZModCharges 8 = records 8 Protected :=
  small (4 : ZMod 8) (by decide) all8

private theorem c9_0 : classify (0 : ZMod 9) 0 := by decide +kernel
private theorem c9_1 : classify (0 : ZMod 9) 1 := by decide +kernel
private theorem c9_2 : classify (0 : ZMod 9) 2 := by decide +kernel
private theorem c9_3 : classify (0 : ZMod 9) 3 := by decide +kernel
private theorem c9_4 : classify (0 : ZMod 9) 4 := by decide +kernel
private theorem c9_5 : classify (0 : ZMod 9) 5 := by decide +kernel
private theorem c9_6 : classify (0 : ZMod 9) 6 := by decide +kernel
private theorem c9_7 : classify (0 : ZMod 9) 7 := by decide +kernel
private theorem c9_8 : classify (0 : ZMod 9) 8 := by decide +kernel
private theorem all9 (d:ZMod 9) : classify (0 : ZMod 9) d := by
  have hd : ∀ d : ZMod 9, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 := by decide +kernel
  rcases hd d with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact c9_0
  · exact c9_1
  · exact c9_2
  · exact c9_3
  · exact c9_4
  · exact c9_5
  · exact c9_6
  · exact c9_7
  · exact c9_8
private theorem s9 : ZModCharges 9 = records 9 Protected :=
  small (0 : ZMod 9) (by decide) all9

private theorem c10_0 : classify (0 : ZMod 10) 0 := by decide +kernel
private theorem c10_1 : classify (0 : ZMod 10) 1 := by decide +kernel
private theorem c10_2 : classify (0 : ZMod 10) 2 := by decide +kernel
private theorem c10_3 : classify (0 : ZMod 10) 3 := by decide +kernel
private theorem c10_4 : classify (0 : ZMod 10) 4 := by decide +kernel
private theorem c10_5 : classify (0 : ZMod 10) 5 := by decide +kernel
private theorem c10_6 : classify (0 : ZMod 10) 6 := by decide +kernel
private theorem c10_7 : classify (0 : ZMod 10) 7 := by decide +kernel
private theorem c10_8 : classify (0 : ZMod 10) 8 := by decide +kernel
private theorem c10_9 : classify (0 : ZMod 10) 9 := by decide +kernel
private theorem all10 (d:ZMod 10) : classify (0 : ZMod 10) d := by
  have hd : ∀ d : ZMod 10, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by decide +kernel
  rcases hd d with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact c10_0
  · exact c10_1
  · exact c10_2
  · exact c10_3
  · exact c10_4
  · exact c10_5
  · exact c10_6
  · exact c10_7
  · exact c10_8
  · exact c10_9
private theorem s10 : ZModCharges 10 = records 10 Protected :=
  small (0 : ZMod 10) (by decide) all10

private theorem c11_0 : classify (0 : ZMod 11) 0 := by decide +kernel
private theorem c11_1 : classify (0 : ZMod 11) 1 := by decide +kernel
private theorem c11_2 : classify (0 : ZMod 11) 2 := by decide +kernel
private theorem c11_3 : classify (0 : ZMod 11) 3 := by decide +kernel
private theorem c11_4 : classify (0 : ZMod 11) 4 := by decide +kernel
private theorem c11_5 : classify (0 : ZMod 11) 5 := by decide +kernel
private theorem c11_6 : classify (0 : ZMod 11) 6 := by decide +kernel
private theorem c11_7 : classify (0 : ZMod 11) 7 := by decide +kernel
private theorem c11_8 : classify (0 : ZMod 11) 8 := by decide +kernel
private theorem c11_9 : classify (0 : ZMod 11) 9 := by decide +kernel
private theorem c11_10 : classify (0 : ZMod 11) 10 := by decide +kernel
private theorem all11 (d:ZMod 11) : classify (0 : ZMod 11) d := by
  have hd : ∀ d : ZMod 11, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 := by decide +kernel
  rcases hd d with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact c11_0
  · exact c11_1
  · exact c11_2
  · exact c11_3
  · exact c11_4
  · exact c11_5
  · exact c11_6
  · exact c11_7
  · exact c11_8
  · exact c11_9
  · exact c11_10
private theorem s11 : ZModCharges 11 = records 11 Protected :=
  small (0 : ZMod 11) (by decide) all11


lemma agree_below_twelve (m : ℕ) [NeZero m] (hn : m < 12) :
    ZModCharges m = records m Protected := by
  have := NeZero.ne m
  have ho : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 := by omega
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s1
  · exact s2
  · exact s3
  · exact s4
  · exact s5
  · exact s6
  · exact s7
  · exact s8
  · exact s9
  · exact s10
  · exact s11

end CyclicDelay.Small
