import Totals
import Delay

/-!
# A conditional obstruction from integer fluxes
Ordinary cyclic selection rules can conflict with mixed-anomaly conditions.

## i. Overview
We impose the linear flux balance and opposite unit Higgs fluxes explicitly.
The statement concerns the closure of Physlib's full Yukawa source list.
A continuous charge with only holomorphic insertions need not have the same closure.

## ii. Key results
* `subgroup_mu_iff_W1` identifies the relation for each flavor tuple in any abelian group.
* `mu_iff_W1` relates two targets for any complete cyclic record.
* `flux_obstruction` gives their reachability and failure of protection.
* `modelA_cyclic` and `modelA_integer` compare the two charge domains.

## iii. Table of contents
* A. Projection of linear flux constraints
* B. Unrestricted insertions
* C. Weinberg lifts
* D. Worked example

## iv. References
* Krippendorf et al., arXiv:1507.05961, equations (2.4), (2.7) and Table 1, I.1.4.a.
-/

namespace SuperSymmetry.SU5.ChargeSpectrum
open Finset PotentialTerm

variable {n m : ℕ}

/-!
## A. Projection of linear flux constraints
-/

/-- In a single residue fiber, any zero-sum integer weighting projects to zero. -/
lemma flux_sum_zero {I : Type*} (r : ZMod n →+ ZMod m) (B : Finset (ZMod n)) (b : ZMod m)
    (hb : B.image r = {b}) (s : Finset I) (q : I → ZMod n) (N : I → ℤ)
    (hs : ∀ i ∈ s, q i ∈ B) (hN : ∑ i ∈ s, N i = 0) :
    r (∑ i ∈ s, N i • q i) = 0 := by
  rw [map_sum]
  have hq (i) (hi : i ∈ s) : r (q i) = b := by
    have hm := Finset.mem_image_of_mem (f := r) (hs i hi)
    rwa [hb, mem_singleton] at hm
  calc
    _ = ∑ i ∈ s, N i • b := sum_congr rfl fun i hi => by rw [map_zsmul, hq i hi]
    _ = 0 := by rw [← Finset.sum_smul, hN, zero_smul]

/-- Physical input to the conditional obstruction. Labels may be repeated on several
curves. The stored up-type Higgs label is the negative of the physical charge. -/
structure BalancedFlux (x : ChargeSpectrum (ZMod n)) (d u : ZMod n)
    {I J : Type*} (s : Finset I) (v : Finset J) (q : I → ZMod n) (p : J → ZMod n)
    (N : I → ℤ) (M : J → ℤ) : Prop where
  down : x.qHd = some d
  up : x.qHu = some u
  five : ∀ i ∈ s, q i ∈ x.Q5
  ten : ∀ i ∈ v, p i ∈ x.Q10
  sum_five : ∑ i ∈ s, N i = 0
  sum_ten : ∑ i ∈ v, M i = 0
  linear : d - u + (∑ i ∈ s, N i • q i) + (∑ i ∈ v, M i • p i) = 0

variable (x : ChargeSpectrum (ZMod n)) {d u : ZMod n}
  {I J : Type*} {s : Finset I} {v : Finset J} {q : I → ZMod n} {p : J → ZMod n}
  {N : I → ℤ} {M : J → ℤ}

lemma flux_projects (bal : BalancedFlux x d u s v q p N M)
    (r : ZMod n →+ ZMod m) {f t : ZMod m} (hp : x.map r = reducedPair f t) :
    r (d - u) = 0 := by
  have hF : x.Q5.image r = {f} := congrArg ChargeSpectrum.Q5 hp
  have hT : x.Q10.image r = {t} := congrArg ChargeSpectrum.Q10 hp
  have h := congrArg r bal.linear
  rw [map_add, map_add, flux_sum_zero r _ f hF _ q N bal.five bal.sum_five,
    flux_sum_zero r _ t hT _ p M bal.ten bal.sum_ten, add_zero, add_zero, map_zero] at h
  exact h

/-!
## B. Unrestricted insertions
-/
/-- Each W1 flavor tuple pairs with the Higgs bilinear in every subgroup containing
the full Yukawa source list. This identity does not need finite or cyclic charges. -/
lemma subgroup_mu_iff_W1 {A : Type} [AddCommGroup A] (x : ChargeSpectrum A)
    (H : AddSubgroup A) (hY : ∀ a ∈ x.ofYukawaTerms, a ∈ H)
    {v w : A} (hv : v ∈ x.ofPotentialTerm' μ) (hw : w ∈ x.ofPotentialTerm' W1) :
    v ∈ H ↔ w ∈ H := by
  simp [ofPotentialTerm'_μ_finset] at hv
  simp [ofPotentialTerm'] at hw
  obtain ⟨d, u, ⟨hd,hu⟩, rfl⟩ := hv
  obtain ⟨f,i,j,k,⟨hf,hi,hj,hk⟩,rfl⟩ := hw
  have htop : -u+i+j ∈ H := by
    apply hY
    simp [ofYukawaTerms,ofPotentialTerm',hd,hu]
    exact Or.inl ⟨i,j,⟨hi,hj⟩,rfl⟩
  have hbot : d+f+k ∈ H := by
    apply hY
    simp [ofYukawaTerms,ofPotentialTerm',hd,hu]
    exact Or.inr ⟨f,k,⟨hf,hk⟩,rfl⟩
  have hsum : (d-u)+(f+i+j+k) ∈ H := by
    rw [show (d-u)+(f+i+j+k) = (-u+i+j)+(d+f+k) by abel]
    exact H.add_mem htop hbot
  constructor
  · intro h
    simpa using H.sub_mem hsum h
  · intro h
    simpa using H.sub_mem hsum h

variable [NeZero n]

/-- In the projected spectrum the two charges are additive inverses. -/
lemma mu_iff_W1 (hc : x.IsComplete) :
    x.CanGenerate μ ↔ x.CanGenerate W1 := by
  have hm : x.yukawaGCD ∣ n := Nat.gcd_dvd_left _ _
  obtain ⟨f, t, hp⟩ := (reducedPair_exists_iff hm x).mpr ⟨hc, dvd_rfl⟩
  rw [CanGenerate, CanGenerate, term_iff x hm rfl, term_iff x hm rfl, hp]
  simp [allowsTerm_iff_zero_mem_ofPotentialTerm', reducedPair, ofPotentialTerm']
  grind

/-- With linear flux balance, cyclic charge conservation alone permits both the Higgs
bilinear and W1 at some finite insertion orders. -/
lemma flux_obstruction (hc : x.IsComplete) (bal : BalancedFlux x d u s v q p N M) :
    x.CanGenerate μ ∧ x.CanGenerate W1 ∧ ¬ x.Protected := by
  have hm : x.yukawaGCD ∣ n := Nat.gcd_dvd_left _ _
  obtain ⟨f, t, hp⟩ := (reducedPair_exists_iff hm x).mpr ⟨hc, dvd_rfl⟩
  have h := x.flux_projects bal _ hp
  have ht : d - u ∈ x.ofPotentialTerm' μ := by simp [ofPotentialTerm', bal.down, bal.up]
  have hμ : x.CanGenerate μ := ⟨_, ht, (x.reaches_iff hm rfl _).mpr h⟩
  refine ⟨hμ, (x.mu_iff_W1 hc).mp hμ, ?_⟩
  rintro ⟨_, _, hs⟩
  obtain ⟨l, hl⟩ := (x.reaches_iff hm rfl _).mpr h
  apply hs l
  rw [yukawaGeneratesDangerousAtLevel_iff_toFinset, ne_empty_iff_nonempty]
  refine ⟨d - u, mem_inter.mpr ⟨Multiset.mem_toFinset.mpr hl, Multiset.mem_toFinset.mpr ?_⟩⟩
  simp only [phenoConstrainingChargesSP, Multiset.mem_add]
  tauto

end SuperSymmetry.SU5.ChargeSpectrum

/-!
## C. Weinberg lifts
-/
namespace SuperSymmetry.SU5.ChargeSpectrum
open Finset
variable {m q : ℕ} [NeZero m] [NeZero q]

omit [NeZero m] in
private lemma two_val {x : ZMod m} (hne : x ≠ 0) (hx : 2*x = 0) : 2*x.val = m := by
  have h : -x = x := by linear_combination -hx
  exact ((ZMod.neg_eq_self_iff x).mp h).resolve_left hne

omit [NeZero m] in
private lemma residue_twoVal (ha : m ∣ q) {x : ZMod m} (hne : x ≠ 0) (h : 2*x = 0)
    {y : ZMod q} (hy : reduceCharge ha y = x) (hy₂ : 2*y = 0) :
    y = ((x.val * (q/m) : ℕ) : ZMod q) := by
  have hny : y ≠ 0 := fun he => hne <| hy.symm.trans <| by rw [he, map_zero]
  have he : y.val = x.val * (q/m) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [two_val hny hy₂, ← mul_assoc, two_val hne h, Nat.mul_div_cancel' ha]
  rw [← he,ZMod.natCast_zmod_val]

omit [NeZero m] [NeZero q] in
private lemma lift_twoVal (ha : m ∣ q) {x : ZMod m} (hne : x ≠ 0) (h : 2*x = 0) :
    2*((x.val * (q/m) : ℕ) : ZMod q) = 0 := by
  rw [← Nat.cast_ofNat (R := ZMod q) (n := 2), ← Nat.cast_mul, ← mul_assoc, two_val hne h,
    Nat.mul_div_cancel' ha, ZMod.natCast_self]

omit [NeZero q] in
private lemma image_twoVal (ha : m ∣ q) {x : ZMod m} (h : 2*x = 0) :
    reduceCharge ha ((x.val * (q/m) : ℕ) : ZMod q) = if 2 ∣ q/m then 0 else x := by
  rw [show reduceCharge ha = (ZMod.castHom ha (ZMod m)).toAddMonoidHom from rfl]
  change ZMod.castHom ha (ZMod m) _ = _
  rw [map_natCast,Nat.cast_mul,ZMod.natCast_zmod_val]
  split
  · rename_i he
    obtain ⟨k,hk⟩ := he
    rw [hk, Nat.cast_mul, Nat.cast_ofNat]
    linear_combination (k : ZMod m) * h
  · rename_i he
    have hk : q/m = 2*(q/m/2)+1 := by omega
    nth_rw 1 [hk]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    linear_combination ((q/m/2 : ℕ) : ZMod m) * h

/-- A nonzero order-two matter difference lifts to order two only for odd fiber size.
In that case each possible lift of the ten gives exactly one lift of the five-bar. -/
lemma pair_lifts_W3 (ha : m ∣ q) (f t : ZMod m) (hne : f ≠ t+t)
    (h : 2*(f-(t+t)) = 0) :
    #((({z : ZMod q | reduceCharge ha z = f} : Finset (ZMod q)) ×ˢ
      ({z : ZMod q | reduceCharge ha z = t} : Finset (ZMod q))).filter
      (fun p => 2*(p.1 - (p.2+p.2)) = 0)) = if 2 ∣ (q/m) then 0 else (q/m) := by
  let x := f-(t+t)
  let y := ((x.val * (q/m) : ℕ) : ZMod q)
  have hx : x ≠ 0 := sub_ne_zero.mpr hne
  have hy : 2*y = 0 := lift_twoVal ha hx h
  have red : reduceCharge ha y = if 2 ∣ q/m then 0 else x := image_twoVal ha h
  have eq (a b : ZMod q) (hf : reduceCharge ha a = f) (ht : reduceCharge ha b = t)
      (ha' : 2*(a-(b+b)) = 0) : a-(b+b) = y :=
    residue_twoVal ha hx h (by rw [map_sub,map_add,hf,ht]) ha'
  split
  · rename_i even
    rw [ite_eq_left even] at red
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    rintro ⟨a,b⟩ hmem
    simp only [mem_filter, mem_product, mem_univ, true_and] at hmem
    obtain ⟨⟨hf,ht⟩,ha'⟩ := hmem
    rw [← eq a b hf ht ha',map_sub,map_add,hf,ht] at red
    exact hx red
  · rename_i odd
    rw [ite_eq_right odd] at red
    conv_rhs => rw [← residueFiber_card ha t]
    symm
    refine card_bij (fun b _ => (y+(b+b),b)) ?_ ?_ ?_
    · intro b hb
      have ht := (mem_filter.mp hb).2
      simp only [mem_filter, mem_product, mem_univ, map_add, red, ht, x,
        sub_add_cancel, add_sub_cancel_right, hy, and_self]
    · exact fun _ _ _ _ he => congrArg Prod.snd he
    · rintro ⟨a,b⟩ hmem
      simp only [mem_filter, mem_product, mem_univ, true_and] at hmem
      obtain ⟨⟨hf,ht⟩,ha'⟩ := hmem
      exact ⟨b, mem_filter.mpr ⟨mem_univ _,ht⟩,
        Prod.ext (sub_eq_iff_eq_add.mp (eq a b hf ht ha')).symm rfl⟩

end SuperSymmetry.SU5.ChargeSpectrum

/-!
## D. Worked example
The integer spectrum I.1.4.a and its images in all cyclic groups.
The discrete quotients are mathematical tests of the insertion rule.
-/
namespace SuperSymmetry.SU5.ChargeSpectrum
open Finset PotentialTerm

/-- Charge record I.1.4.a, using the sign convention of Physlib for the up Higgs. -/
def modelA (A : Type) [Ring A] [DecidableEq A] : ChargeSpectrum A :=
  ⟨some 2, some (-2), {-1,1}, {-1}⟩

/-- An individual target is accessible with at most l insertions. -/
def AtDepth {A : Type} [AddCommGroup A] (x : ChargeSpectrum A) (T : PotentialTerm) (l : ℕ) :=
  ∃ z ∈ x.ofPotentialTerm' T, z ∈ x.ofYukawaTermsNSum l

private lemma modelA_steps (A : Type) [CommRing A] [DecidableEq A] (l : ℕ) (z : A) :
    z ∈ (modelA A).ofYukawaTermsNSum l ↔ ∃ j ≤ l, z = j • (2 : A) := by
  apply CyclicDelay.mem_steps
  intro w
  simp [modelA, ofYukawaTerms, ofPotentialTerm']
  grind

private lemma modelA_W1 (A : Type) [CommRing A] [DecidableEq A] (l : ℕ) :
    (modelA A).AtDepth W1 l ↔
      ∃ j : ℕ, j ≤ l ∧ ((j : A)*2 = -4 ∨ (j : A)*2 = -2) := by
  simp only [AtDepth, modelA_steps, nsmul_eq_mul]
  simp [ofPotentialTerm', modelA]
  grind

private lemma modelA_mu (A : Type) [CommRing A] [DecidableEq A] (l : ℕ) :
    (modelA A).AtDepth μ l ↔ ∃ j : ℕ, j ≤ l ∧ (j : A)*2 = 4 := by
  simp only [AtDepth, modelA_steps, nsmul_eq_mul]
  simp [ofPotentialTerm', modelA]
  grind

lemma modelA_integer (l : ℕ) :
    ((modelA ℤ).AtDepth μ l ↔ 2 ≤ l) ∧ ¬ (modelA ℤ).AtDepth W1 l := by
  rw [modelA_mu, modelA_W1]
  constructor
  · exact ⟨by rintro ⟨j,h,e⟩; omega, fun h => ⟨2,h,by norm_num⟩⟩
  · rintro ⟨j,h,e⟩
    omega

lemma modelA_cyclic (l : ℕ) :
    ((modelA (ZMod 12)).AtDepth μ l ↔ 2 ≤ l) ∧
      ((modelA (ZMod 12)).AtDepth W1 l ↔ 4 ≤ l) := by
  rw [modelA_mu, modelA_W1]
  constructor
  · refine ⟨?_, fun h => ⟨2,h,by decide⟩⟩
    rintro ⟨j,h,e⟩
    by_contra! ht
    have : j ≤ 1 := by omega
    interval_cases j <;> revert e <;> decide
  · refine ⟨?_, fun h => ⟨4,h,by decide⟩⟩
    rintro ⟨j,h,e⟩
    by_contra! ht
    have : j ≤ 3 := by omega
    interval_cases j <;> revert e <;> decide

lemma modelA_reduction (n : ℕ) :
    (modelA ℤ).map (Int.castRingHom (ZMod n)).toAddMonoidHom = modelA (ZMod n) := by
  simp [ChargeSpectrum.map, modelA]

lemma modelA_flux (n : ℕ) :
    BalancedFlux (modelA (ZMod n)) 2 (-2)
      ({false,true} : Finset Bool) ({0} : Finset ℕ)
      (fun b => if b then 1 else -1) (fun _ => -1)
      (fun b => if b then -2 else 2) (fun _ => 0) := by
  constructor
  · rfl
  · rfl
  · intro b _
    cases b <;> simp [modelA]
  · simp [modelA]
  · simp
  · simp
  · simp

/-- For any finite reduction, μ first appears at depth two unless already neutral.
The first W1 depth is the additive order of two minus two, truncated at zero. -/
lemma modelA_all_orders (n : ℕ) [NeZero n] (l : ℕ) :
    ((modelA (ZMod n)).AtDepth μ l ↔ n / n.gcd 2 ≤ 2 ∨ 2 ≤ l) ∧
      ((modelA (ZMod n)).AtDepth W1 l ↔ n / n.gcd 2 ≤ l + 2) := by
  rw [modelA_mu, modelA_W1]
  let r := n / n.gcd 2
  have hp : 0 < r := Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left 2 (NeZero.pos n))
  have h (j : ℕ) : r ∣ j ↔ (j : ZMod n)*2 = 0 := by
    have hr : addOrderOf (2 : ZMod n) = r := by
      simpa [r] using ZMod.addOrderOf_coe 2 (NeZero.ne n)
    rw [← hr, addOrderOf_dvd_iff_nsmul_eq_zero, nsmul_eq_mul]
  have small : r ≤ 2 ↔ (4 : ZMod n) = 0 := by
    have hr : r ≤ 2 ↔ r ∣ 2 := by
      constructor
      · intro e
        interval_cases r <;> decide
      · exact Nat.le_of_dvd (by decide)
    rw [hr, h, Nat.cast_ofNat]
    ring_nf
  have h1 (j : ℕ) : (j : ZMod n)*2 = -4 ↔ r ∣ j+2 := by
    rw [h, Nat.cast_add, Nat.cast_ofNat]
    constructor <;> intro e <;> linear_combination e
  have h2 (j : ℕ) : (j : ZMod n)*2 = -2 ↔ r ∣ j+1 := by
    rw [h, Nat.cast_add, Nat.cast_one]
    constructor <;> intro e <;> linear_combination e
  constructor
  · rw [show n / n.gcd 2 = r from rfl, small]
    constructor
    · rintro ⟨j,hj,e⟩
      by_cases hj' : 2 ≤ l
      · exact Or.inr hj'
      left
      have : j ≤ 1 := by omega
      interval_cases j <;> norm_num at e
      · exact e.symm
      · linear_combination -2 * e
    · rintro (e|hl)
      · exact ⟨0, Nat.zero_le _, by rw [Nat.cast_zero,zero_mul,e]⟩
      · exact ⟨2, hl, by rw [Nat.cast_ofNat]; ring⟩
  · simp only [h1,h2]
    change (∃ j : ℕ, j ≤ l ∧ (r ∣ j+2 ∨ r ∣ j+1)) ↔ r ≤ l+2
    constructor
    · rintro ⟨j,hj,hj'|hj'⟩
      · exact (Nat.le_of_dvd (by omega : 0 < j+2) hj').trans (by omega)
      · exact (Nat.le_of_dvd (by omega : 0 < j+1) hj').trans (by omega)
    · intro hl
      by_cases hr : r = 1
      · exact ⟨0,Nat.zero_le _,Or.inr (by rw [hr])⟩
      · exact ⟨r-2,by omega,Or.inl (by rw [Nat.sub_add_cancel (by omega)])⟩

end SuperSymmetry.SU5.ChargeSpectrum
