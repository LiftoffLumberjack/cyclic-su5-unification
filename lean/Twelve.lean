import Delay
import Totals
/-!
# Order twelve, checked in the Lean kernel

Every surviving tuple has all singleton subrecords passing the same four-level
test. We enumerate the 12^4 singleton possibilities by fixed d, projecting to a
necessary test on the 15 sums of at most four Yukawa charges. The only exceptional
rows have no allowable proper enlargement. For the other rows we prove that all
attainable charges appear within three steps, even for mixed Yukawa terms. This
avoids enumerating the two full matter powersets.
-/
namespace CyclicDelay
open SuperSymmetry.SU5
open SuperSymmetry.SU5.ChargeSpectrum

abbrev A := ZMod 12
/-- The twelve candidate exceptions as (d,u,f,t), prior to singleton encoding. -/
def rows : Finset (A × A × A × A) :=
  {(1,6,9,4), (1,7,2,9), (1,8,5,4), (5,4,1,8), (5,6,9,8), (5,11,10,9),
   (7,1,2,3), (7,6,3,4), (7,8,11,4), (11,4,7,8), (11,5,10,3), (11,6,3,8)}

def ok (d u f t : A) (r : A) : Prop :=
  r ≠ d-u ∧ r ≠ -u+f ∧ r ≠ f+f+t ∧ r ≠ d+t+t+t ∧ r ≠ d-u-u+f ∧ r ≠ f+t+t+t

instance (d u f t r : A) : Decidable (ok d u f t r) := by unfold ok; infer_instance

def four (p : A → Prop) (a b : A) : Prop :=
  p 0 ∧ p a ∧ p b ∧ p (a+a) ∧ p (a+b) ∧ p (b+b) ∧
  p (a+a+a) ∧ p (a+a+b) ∧ p (a+b+b) ∧ p (b+b+b) ∧
  p (a+a+a+a) ∧ p (a+a+a+b) ∧ p (a+a+b+b) ∧ p (a+b+b+b) ∧ p (b+b+b+b)

instance (p : A → Prop) [DecidablePred p] (a b : A) : Decidable (four p a b) := by
  unfold four; infer_instance

def regular (a : A) : Prop := a = 0 ∨ a = 4 ∨ a = 6 ∨ a = 8
instance (a : A) : Decidable (regular a) := by unfold regular; infer_instance

def check (d u f t : A) := four (ok d u f t) (-u+t+t) (d+f+t)
instance (d u f t : A) : Decidable (check d u f t) := by unfold check; infer_instance

def classify (d : A) : Prop :=
  ∀ u f t : A, check d u f t →
    (regular (-u+t+t) ∧ regular (d+f+t)) ∨ (d,u,f,t) ∈ rows

instance (d : A) : Decidable (classify d) := by unfold classify; infer_instance

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
def encode (r : A × A × A × A) := single r.1 r.2.1 r.2.2.1 r.2.2.2
def late := rows.image encode
lemma count : late.card = 12 := by decide +kernel
/-- Testing one extra F label, including a mixed-source hit on Λ. -/
lemma no_extra_F :
    ∀ r ∈ rows, ∀ a : A, check r.1 r.2.1 a r.2.2.2 →
    (let z := r.1+r.2.2.1+r.2.2.2; z+z+z ≠ a+a+r.2.2.2) →
    a = r.2.2.1 := by
  intro r hr
  simp only [rows, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

lemma no_extra_T :
    ∀ r ∈ rows, ∀ a : A, check r.1 r.2.1 r.2.2.1 a → a = r.2.2.2 := by
  intro r hr
  simp only [rows, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem c0 : classify 0 := by decide +kernel
private theorem c1 : classify 1 := by decide +kernel
private theorem c2 : classify 2 := by decide +kernel
private theorem c3 : classify 3 := by decide +kernel
private theorem c4 : classify 4 := by decide +kernel
private theorem c5 : classify 5 := by decide +kernel
private theorem c6 : classify 6 := by decide +kernel
private theorem c7 : classify 7 := by decide +kernel
private theorem c8 : classify 8 := by decide +kernel
private theorem c9 : classify 9 := by decide +kernel
private theorem c10 : classify 10 := by decide +kernel
private theorem c11 : classify 11 := by decide +kernel
private theorem allClassified (d : A) : classify d := by
  have hd : ∀ d : A, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨
      d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 := by decide +kernel
  rcases hd d with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7
  · exact c8
  · exact c9
  · exact c10
  · exact c11

private theorem addStep {x : ChargeSpectrum A} {k : ℕ} {r a : A}
    (h : r ∈ x.ofYukawaTermsNSum k) (ha : a ∈ x.ofYukawaTerms) :
    r+a ∈ x.ofYukawaTermsNSum (k+1) := by
  rw [ofYukawaTermsNSum, Multiset.mem_add]
  exact Or.inr (Multiset.mem_bind.mpr ⟨r, h, Multiset.mem_map.mpr ⟨a, ha, rfl⟩⟩)

private theorem four_ok {x : ChargeSpectrum A} {a b : A} {d u f t : A}
    (inc : single d u f t ⊆ x) (h4 : ¬ x.YukawaGeneratesDangerousAtLevel 4)
    (ha : a ∈ x.ofYukawaTerms) (hb : b ∈ x.ofYukawaTerms) :
    four (ok d u f t) a b := by
  have safe (r : A) {k : ℕ} (h : r ∈ x.ofYukawaTermsNSum k) (hk : k ≤ 4) :
      ok d u f t r := by
    have ht : r ∉ (single d u f t).phenoConstrainingChargesSP := by
      intro hh
      apply h4
      apply yukawaGeneratesDangerousAtLevel_of_le hk
      rw [yukawaGeneratesDangerousAtLevel_iff_toFinset, Finset.ne_empty_iff_nonempty]
      exact ⟨r,Finset.mem_inter.mpr ⟨Multiset.mem_toFinset.mpr h,
        Multiset.mem_toFinset.mpr (phenoConstrainingChargesSP_mono inc hh)⟩⟩
    simpa only [single_targets, not_or, ok, ne_eq] using ht
  have h0 : (0 : A) ∈ x.ofYukawaTermsNSum 0 := by simp [ofYukawaTermsNSum]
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

private theorem check_single {x : ChargeSpectrum A} {d u f t : A}
    (inc : single d u f t ⊆ x) (h4 : ¬ x.YukawaGeneratesDangerousAtLevel 4) :
    check d u f t := by
  exact four_ok inc h4
    (ofYukawaTerms_subset_of_subset inc ((single_sources d u f t _).mpr (.inl rfl)))
    (ofYukawaTerms_subset_of_subset inc ((single_sources d u f t _).mpr (.inr rfl)))

private theorem isolate {d u : A} {F T : Finset A}
    (h4 : ¬ (ChargeSpectrum.mk (some d) (some u) F T).YukawaGeneratesDangerousAtLevel 4)
    {f t : A} (hf : f ∈ F) (ht : t ∈ T) (hr : (d,u,f,t) ∈ rows) :
    ChargeSpectrum.mk (some d) (some u) F T ∈ late := by
  have sub {a b : A} (ha : a ∈ F) (hb : b ∈ T) :
      single d u a b ⊆ ChargeSpectrum.mk (some d) (some u) F T := by
    simp [ChargeSpectrum.subset_def, single, ha, hb]
  have hF : F = {f} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨hf, ?_⟩
    intro a ha
    apply no_extra_F _ hr a (check_single (sub ha ht) h4)
    have hb := ofYukawaTerms_subset_of_subset (sub hf ht)
      ((single_sources d u f t _).mpr (Or.inr rfl))
    have hj := four_ok (sub ha ht) h4 hb hb
    exact hj.2.2.2.2.2.2.1.2.2.1
  have hT := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨ht, fun b hb => no_extra_T _ hr b (check_single (sub hf hb) h4)⟩
  rw [hF, hT]
  exact Finset.mem_image.mpr ⟨_, hr, rfl⟩

private def evenCharge (r : A) := 6*r = 0
private instance (r : A) : Decidable (evenCharge r) := by unfold evenCharge; infer_instance

private def tiny (p r : A) := r = 0 ∨ r = p ∨ r = p+p
private instance (p r : A) : Decidable (tiny p r) := by unfold tiny; infer_instance

private theorem regEven : ∀ p : A, regular p → evenCharge p := by decide +kernel

private theorem tiny_closed :
    ∀ p x y : A, regular p → tiny p x → tiny p y → tiny p (x+y) := by decide +kernel

private theorem cover_even : ∀ p q r : A, regular p → p ≠ 0 → evenCharge q →
    ¬ tiny p q → evenCharge r → r = 0 ∨ r = p ∨ r = q ∨ r = p+p ∨ r = p+q ∨
      r = q+q ∨ r = p+p+q ∨ r = q+q+p := by decide +kernel
lemma exact_rows : ∀ x ∈ late, x.IsComplete ∧ ¬ x.IsPhenoConstrained ∧
    ¬ x.YukawaGeneratesDangerousAtLevel 4 ∧ x.YukawaGeneratesDangerousAtLevel 5 := by
  intro x hx
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hx
  simp only [rows, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem inductiveSums (x : ChargeSpectrum A) (c : A → Prop)
    (zero : c 0) (sources : ∀ a ∈ x.ofYukawaTerms, c a)
    (closed : ∀ a b, c a → c b → c (a+b)) (k : ℕ) (r : A)
    (h : r ∈ x.ofYukawaTermsNSum k) : c r := by
  induction k generalizing r with
  | zero => simp [ofYukawaTermsNSum] at h; simpa [h]
  | succ k ih =>
    simp only [ofYukawaTermsNSum, Multiset.mem_add, Multiset.mem_bind, Multiset.mem_map] at h
    rcases h with h | ⟨a,ha,b,hb,rfl⟩
    · exact ih r h
    · exact closed _ _ (ih _ ha) (sources b hb)

/-- With only even sources and one nonzero regular source, every attainable label
is attained in at most three insertions. -/
private theorem short (x : ChargeSpectrum A) {p : A} (hp : p ∈ x.ofYukawaTerms)
    (hr : regular p) (h0 : p ≠ 0) (he : ∀ a ∈ x.ofYukawaTerms, evenCharge a)
    (k : ℕ) (r : A) (h : r ∈ x.ofYukawaTermsNSum k) :
    ∃ j ≤ 3, r ∈ x.ofYukawaTermsNSum j := by
  have step0 : (0 : A) ∈ x.ofYukawaTermsNSum 0 := by simp [ofYukawaTermsNSum]
  have stepP : p ∈ x.ofYukawaTermsNSum 1 := by simpa using addStep step0 hp
  by_cases hsm : ∀ a ∈ x.ofYukawaTerms, tiny p a
  · have H := inductiveSums x (tiny p) (.inl rfl) hsm
      (fun a b => tiny_closed p a b hr) k r h
    rcases H with rfl | rfl | rfl
    · exact ⟨0, by decide, step0⟩
    · exact ⟨1, by decide, stepP⟩
    · exact ⟨2, by decide, addStep stepP hp⟩
  · obtain ⟨q,hq,out⟩ : ∃ q ∈ x.ofYukawaTerms, ¬ tiny p q := by
      by_contra hn
      exact hsm fun q hq => by_contra fun nq => hn ⟨q,hq,nq⟩
    have stepQ : q ∈ x.ofYukawaTermsNSum 1 := by simpa using addStep step0 hq
    have hE := inductiveSums x evenCharge (by decide) he
      (by intro a b h₁ h₂; unfold evenCharge at *; rw [mul_add,h₁,h₂,zero_add]) k r h
    rcases cover_even p q r hr h0 (he q hq) out hE with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by decide, step0⟩
    · exact ⟨1, by decide, stepP⟩
    · exact ⟨1, by decide, stepQ⟩
    · exact ⟨2, by decide, addStep stepP hp⟩
    · exact ⟨2, by decide, addStep stepP hq⟩
    · exact ⟨2, by decide, addStep stepQ hq⟩
    · exact ⟨3, by decide, addStep (addStep stepP hp) hq⟩
    · exact ⟨3, by decide, addStep (addStep stepQ hq) hp⟩

private theorem combine {d u f t v : A}
    (h₀ : regular (-u+t+t)) (h₁ : regular (d+f+t)) (h₂ : regular (d+f+v)) :
    evenCharge (-u+t+v) := by
  have ht : -u+t+v = (-u+t+t) - (d+f+t) + (d+f+v) := by abel
  unfold evenCharge
  rw [ht, mul_add, mul_sub, regEven _ h₀, regEven _ h₁, regEven _ h₂, sub_zero, add_zero]

/-- Mixed top charges equal an ordinary top charge plus the difference of
two bottom charges. Hence all sources are even outside the exceptional rows. -/
private theorem short_of_no_late (x : ChargeSpectrum A) (hc : x.IsComplete)
    (h4 : ¬ x.YukawaGeneratesDangerousAtLevel 4) (hn : x ∉ late)
    (k : ℕ) (r : A) (h : r ∈ x.ofYukawaTermsNSum k) :
    ∃ j ≤ 3, r ∈ x.ofYukawaTermsNSum j := by
  rcases x with ⟨(_|d), (_|u), F, T⟩
  all_goals simp [IsComplete] at hc
  let x : ChargeSpectrum A := ⟨some d,some u,F,T⟩
  have H {f t : A} (hf : f ∈ F) (ht : t ∈ T) :
      regular (-u+t+t) ∧ regular (d+f+t) := by
    have sub : single d u f t ⊆ x := by simp [x, ChargeSpectrum.subset_def, single, hf, ht]
    exact (allClassified d u f t (check_single sub h4)).resolve_right
      (fun hbad => hn (isolate h4 hf ht hbad))
  obtain ⟨⟨f,hf⟩,_⟩ := hc
  have mix (y : A) (hy : y ∈ x.ofYukawaTerms) :
      evenCharge y ∧ (¬ (∃ a ∈ x.ofYukawaTerms, regular a ∧ a ≠ 0) → y = 0) := by
    have zero {f t : A} (hf : f ∈ F) (ht : t ∈ T)
        (hneg : ¬ (∃ a ∈ x.ofYukawaTerms, regular a ∧ a ≠ 0)) :
        -u+t+t = 0 ∧ d+f+t = 0 := by
      have sub : single d u f t ⊆ x := by simp [x, ChargeSpectrum.subset_def, single, hf, ht]
      constructor
      · by_contra ht'
        exact hneg ⟨_,ofYukawaTerms_subset_of_subset sub
          ((single_sources _ _ _ _ _).mpr (.inl rfl)), (H hf ht).1, ht'⟩
      · by_contra hb'
        exact hneg ⟨_,ofYukawaTerms_subset_of_subset sub
          ((single_sources _ _ _ _ _).mpr (.inr rfl)), (H hf ht).2, hb'⟩
    simp [x,ofYukawaTerms,ofPotentialTerm',Multiset.mem_map] at hy
    rcases hy with ⟨t,v,⟨ht,hv⟩,rfl⟩ | ⟨g,t,⟨hg,ht⟩,rfl⟩
    · refine ⟨combine (H hf ht).1 (H hf ht).2 (H hf hv).2,fun hneg => ?_⟩
      have ht' : t = v := add_left_cancel ((zero hf ht hneg).2.trans (zero hf hv hneg).2.symm)
      rw [← ht']
      exact (zero hf ht hneg).1
    · exact ⟨regEven _ (H hg ht).2,fun hneg => (zero hg ht hneg).2⟩
  by_cases hz : ∃ a ∈ x.ofYukawaTerms, regular a ∧ a ≠ 0
  · obtain ⟨a,ha,hreg,hnz⟩ := hz
    exact short x ha hreg hnz (fun b hb => (mix b hb).1) k r h
  · have he := inductiveSums x (· = 0) rfl (fun b hb => (mix b hb).2 hz)
      (by intro a b ha hb; simp [ha,hb]) k r h
    exact ⟨0,by decide,by simp [he,ofYukawaTermsNSum]⟩

/-- Exact decomposition of the Physlib depth-four result, as raw charge records. -/
lemma split_twelve : ZModCharges 12 = records 12 Protected ∪ late := by
  ext x
  rw [mem_four, Finset.mem_union, mem_records]
  constructor
  · rintro ⟨hc,hd,h4⟩
    by_cases hm : x ∈ late
    · exact .inr hm
    refine .inl ⟨hc,hd,?_⟩
    intro k hk
    rw [yukawaGeneratesDangerousAtLevel_iff_toFinset, Finset.ne_empty_iff_nonempty] at hk
    obtain ⟨r,hr⟩ := hk
    obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hr
    obtain ⟨j,hj,h⟩ := short_of_no_late x hc h4 hm k r (Multiset.mem_toFinset.mp h1)
    apply h4
    apply yukawaGeneratesDangerousAtLevel_of_le (show j ≤ 4 by omega)
    rw [yukawaGeneratesDangerousAtLevel_iff_toFinset,Finset.ne_empty_iff_nonempty]
    exact ⟨r, Finset.mem_inter.mpr ⟨Multiset.mem_toFinset.mpr h, h2⟩⟩
  · rintro (⟨hc,hd,h⟩|h)
    · exact ⟨hc,hd,h 4⟩
    · obtain ⟨hc,hd,h4,_⟩ := exact_rows _ h
      exact ⟨hc,hd,h4⟩

private theorem protected_disjoint {n : ℕ} [NeZero n] (s : Finset (ChargeSpectrum (ZMod n)))
    (hs : ∀ x ∈ s, x.YukawaGeneratesDangerousAtLevel 5) :
    Disjoint (records n Protected) s := by
  apply Finset.disjoint_left.mpr
  intro x hp hx
  rw [mem_records] at hp
  exact hp.2.2 5 (hs x hx)

lemma disjoint_twelve : Disjoint (records 12 Protected) late :=
  protected_disjoint (n := 12) late (fun x hx => (exact_rows x hx).2.2.2)

lemma count_four_twelve : (ZModCharges 12).card = 2352 := by
  rw [split_twelve, Finset.card_union_of_disjoint disjoint_twelve, protected_twelve, count]

lemma count_delayed_twelve : (ZModCharges 12 \ records 12 Protected).card = 12 := by
  rw [split_twelve, Finset.union_sdiff_left, Finset.sdiff_eq_self_of_disjoint disjoint_twelve.symm, count]

end CyclicDelay
