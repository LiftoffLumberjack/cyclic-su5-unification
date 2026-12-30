import Benchmarks

/-!
# Family multiplicities and an extra parity

The light Higgs has even parity in the example of Lee et al., 1102.3595,
Table 3.2. Only the support of a Yukawa matrix is at issue. No assumptions
about coefficients, masses or extra heavy states enter.
-/
namespace RSelection.Parity

/-- A permutation supported entirely on allowed entries. -/
def Supports {k : ℕ} (p q : Fin k → ZMod 2) (σ : Equiv.Perm (Fin k)) : Prop :=
  ∀ i, p i + q (σ i) = 0

/-- A necessary condition for even one nonvanishing determinant monomial. -/
lemma necessary {k : ℕ} (p q : Fin k → ZMod 2) (σ : Equiv.Perm (Fin k))
    (h : Supports p q σ) : (∑ i, p i) + ∑ i, q i = 0 := by
  rw [← Equiv.sum_comp σ q, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero (fun i _ => h i)

def tens (i : Fin 3) : ZMod 2 := if i = 0 then 0 else 1
def fives (i : Fin 3) : ZMod 2 := if i = 0 then 1 else 0

/-- The parity patterns (0,1,1) and (1,0,0) exclude every full matching. -/
lemma no_matching (σ : Equiv.Perm (Fin 3)) : ¬ Supports tens fives σ := by
  intro h
  have e := necessary _ _ _ h
  exact (show (∑ i, tens i) + ∑ i, fives i ≠ 0 by decide) e

/-- Two entries on different rows and columns remain possible. -/
lemma two_entries : tens 0 + fives 1 = 0 ∧ tens 1 + fives 0 = 0 := by decide

/-- The up sector with identical parity lists admits a diagonal matching. -/
lemma up_diagonal : Supports tens tens (Equiv.refl _) := by
  intro i
  simp only [Equiv.refl_apply]
  exact (show ∀ z : ZMod 2, z+z=0 by decide) _

/-- The universal R charges in Table 3.1 of 1012.4574 permit every entry
with a zero-charge Higgs. This statement only tests the residual R factor. -/
lemma universal_R (p q : Fin 3 → ZMod 4)
    (h : ∀ i, p i = 1) (g : ∀ i, q i = 1) (i j : Fin 3) : p i + q j + 0 = 2 := by
  rw [h, g]
  decide

end RSelection.Parity
