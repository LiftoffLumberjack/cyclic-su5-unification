/-
Deciding existence for every cyclic order.
The small obstructions use algebra plus tables of at most two residues.
No enumeration of the powerset and no native evaluation are needed.
-/
import Delay

namespace CyclicDelay
open SuperSymmetry.SU5
open SuperSymmetry.SU5.ChargeSpectrum

variable {n : ℕ} [NeZero n]

def witness (n : ℕ) : ChargeSpectrum (ZMod n) := single (-1) 2 0 1

omit [NeZero n] in
private theorem witness_source (w : ZMod n) :
    w ∈ (witness n).ofYukawaTerms ↔ w = 0 ∨ w = 0 := by
  rw [witness, single_sources, show (-2 + 1 + 1 : ZMod n) = 0 by ring,
    show (-1 + 0 + 1 : ZMod n) = 0 by ring]

private theorem witness_direct (h : n = 4 ∨ 6 ≤ n) : ¬ (witness n).IsPhenoConstrained := by
  rw [witness, single_direct, single_targets]
  rcases h with rfl | hn
  · decide
  have nz (j : ℕ) (hpos : 0 < j) (hlt : j < n) : (0 : ZMod n) ≠ j := by
    intro h
    exact (Nat.not_le.mpr hlt) (Nat.le_of_dvd hpos ((ZMod.natCast_eq_zero_iff _ _).mp h.symm))
  have h1 : (0 : ZMod n) ≠ 1 := by simpa using nz 1 (by omega) (by omega)
  have h2 : (0 : ZMod n) ≠ 2 := by simpa using nz 2 (by omega) (by omega)
  have h3 : (0 : ZMod n) ≠ 3 := by simpa using nz 3 (by omega) (by omega)
  have h5 : (0 : ZMod n) ≠ 5 := by simpa using nz 5 (by omega) (by omega)
  rintro ((h|h|h|h|h|h)|h|h)
  · apply h3; calc
      _ = - (0 : ZMod n) := (neg_zero).symm
      _ = _ := by rw [h]; ring
  · apply h2; calc
      _ = - (0 : ZMod n) := (neg_zero).symm
      _ = _ := by simpa using congrArg Neg.neg h
  · exact h1 (by simpa using h)
  · exact h2 (h.trans (by ring))
  · apply h5; calc
      _ = - (0 : ZMod n) := (neg_zero).symm
      _ = _ := (congrArg Neg.neg h).trans (by ring)
  · exact h3 (h.trans (by ring))
  · exact h2 (h.trans (by ring))
  · exact h2 (h.trans (by ring))

/-- This record works for every depth at once, with the advertised charges. -/
lemma witness_all (h : n = 4 ∨ 6 ≤ n) :
    (witness n).IsComplete ∧ ¬ (witness n).IsPhenoConstrained ∧
      ∀ k, ¬ (witness n).YukawaGeneratesDangerousAtLevel k := by
  have hd := witness_direct h
  refine ⟨by simp [witness, single, IsComplete], hd, ?_⟩
  intro k old
  obtain ⟨j,_,hj⟩ := (danger_steps _ 0 witness_source k).mp old
  rw [smul_zero] at hj
  exact hd ((single_direct _ _ _ _).mpr (Or.inl hj))

omit [NeZero n] in
private theorem zero_step (x : ChargeSpectrum (ZMod n)) : 0 ∈ x.ofYukawaTermsNSum 0 := by
  simp [ofYukawaTermsNSum]

omit [NeZero n] in
private theorem add_step {x : ChargeSpectrum (ZMod n)} {k : ℕ} {a b : ZMod n}
    (ha : a ∈ x.ofYukawaTermsNSum k) (hb : b ∈ x.ofYukawaTerms) :
    a + b ∈ x.ofYukawaTermsNSum (k+1) := by
  rw [ofYukawaTermsNSum, Multiset.mem_add]
  exact Or.inr (Multiset.mem_bind.mpr ⟨a, ha, Multiset.mem_map.mpr ⟨b, hb, rfl⟩⟩)

omit [NeZero n] in
private theorem forbid {x : ChargeSpectrum (ZMod n)} {k : ℕ} {a : ZMod n}
    (h4 : ¬ x.YukawaGeneratesDangerousAtLevel 4)
    (hle : k ≤ 4) (ht : a ∈ x.phenoConstrainingChargesSP) (ha : a ∈ x.ofYukawaTermsNSum k) :
    False := by
  apply h4
  apply yukawaGeneratesDangerousAtLevel_of_le hle
  rw [yukawaGeneratesDangerousAtLevel_iff_toFinset, Finset.ne_empty_iff_nonempty]
  exact ⟨a,Finset.mem_inter.mpr ⟨Multiset.mem_toFinset.mpr ha,Multiset.mem_toFinset.mpr ht⟩⟩

private theorem singleton_of_nonempty (h : (ZModCharges n).Nonempty) :
    ∃ d u f t : ZMod n, ¬ (single d u f t).YukawaGeneratesDangerousAtLevel 4 := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨hc,_,h4⟩ := (mem_four _).mp hx
  rcases x with ⟨(_|d), (_|u), F, T⟩
  all_goals simp [IsComplete] at hc
  obtain ⟨⟨f,hf⟩,t,ht⟩ := hc
  refine ⟨d,u,f,t,fun h => h4 (yukawaGeneratesDangerousAtLevel_of_subset ?_ h)⟩
  simp [ChargeSpectrum.subset_def, single, hf, ht]

/-- For the groups of order at most three, a nonzero Yukawa source reaches every
residue in at most two steps. If both vanish, at least one target vanishes. -/
private theorem small_obstruction
    (cover : ∀ y z : ZMod n, y = 0 ∨ z = 0 ∨ z = y ∨ z = y+y)
    (target : ∀ f t : ZMod n, (-f-t)-(t+t) = 0 ∨ -(t+t)+f = 0 ∨
      f+f+t = 0 ∨ (-f-t)-(t+t)-(t+t)+f = 0) :
    ¬ (ZModCharges n).Nonempty := by
  intro h
  obtain ⟨d,u,f,t,h4⟩ := singleton_of_nonempty h
  have mu := (single_targets d u f t (d-u)).mpr (Or.inl rfl)
  have force (a : ZMod n) (ha : a ∈ (single d u f t).ofYukawaTerms) : a = 0 := by
    have one : a ∈ (single d u f t).ofYukawaTermsNSum 1 := by
      simpa using add_step (zero_step _) ha
    rcases cover a (d-u) with hh | hh | hh | hh
    · exact hh
    · exact False.elim (forbid h4 (by decide : 0 ≤ 4) mu (hh.symm ▸ zero_step _))
    · exact False.elim (forbid h4 (by decide : 1 ≤ 4) mu (hh.symm ▸ one))
    · exact False.elim (forbid h4 (by decide : 2 ≤ 4) mu (hh.symm ▸ add_step one ha))
  have htop := force _ ((single_sources d u f t _).mpr (Or.inl rfl))
  have hbot := force _ ((single_sources d u f t _).mpr (Or.inr rfl))
  have hu : u = t+t := by rw [add_assoc] at htop; exact neg_add_eq_zero.mp htop
  have hd : d = -f-t := calc
    d = (d+f+t)-f-t := by abel
    _ = -f-t := by rw [hbot,zero_sub]
  subst u d
  apply forbid h4 (by decide : 0 ≤ 4) _ (zero_step _)
  rw [single_targets]
  rcases target f t with h | h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr (Or.inl h.symm))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.symm))))

/-- The W4 charge is the sum of two top and one bottom charge modulo five. -/
private theorem five_obstruction : ¬ (ZModCharges 5).Nonempty := by
  intro h
  obtain ⟨d,u,f,t,h4⟩ := singleton_of_nonempty h
  have htop := (single_sources d u f t _).mpr (Or.inl rfl)
  have hbot := (single_sources d u f t _).mpr (Or.inr rfl)
  have hit := add_step (add_step (add_step (zero_step _) htop) htop) hbot
  apply forbid h4 (by decide : 3 ≤ 4) _ hit
  rw [single_targets]
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
  calc
    _ = d-u-u+f + 5*t := by ring
    _ = _ := by rw [show (5 : ZMod 5) = 0 by decide, zero_mul, add_zero]

private theorem small₁ : ¬ (ZModCharges 1).Nonempty := small_obstruction (by decide) (by decide)
private theorem small₂ : ¬ (ZModCharges 2).Nonempty := small_obstruction (by decide) (by decide)
private theorem small₃ : ¬ (ZModCharges 3).Nonempty := small_obstruction (by decide) (by decide)

lemma exists_four_iff : (ZModCharges n).Nonempty ↔ n = 4 ∨ 6 ≤ n := by
  constructor
  · intro h
    have hn := NeZero.ne n
    by_contra hi
    have : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact small₁ h
    · exact small₂ h
    · exact small₃ h
    · exact five_obstruction h
  · intro h
    obtain ⟨hc,hd,hs⟩ := witness_all h
    exact ⟨_, (mem_four _).mpr ⟨hc,hd,hs 4⟩⟩

lemma exists_all_iff :
    (∃ x : ChargeSpectrum (ZMod n), x.IsComplete ∧ ¬ x.IsPhenoConstrained ∧
      ∀ k, ¬ x.YukawaGeneratesDangerousAtLevel k) ↔ n = 4 ∨ 6 ≤ n := by
  constructor
  · rintro ⟨x,hc,hd,hs⟩
    exact exists_four_iff.mp ⟨x, (mem_four x).mpr ⟨hc,hd,hs 4⟩⟩
  · intro h
    exact ⟨witness n,witness_all h⟩

end CyclicDelay
