import Lower

/-!
# Sharp first-hit theorem for cyclic SU(5) charge spectra

The cutoff concerns the union of the six designated superpotential targets.
The same maximum holds when both direct Kähler exclusions are imposed.
-/
namespace Cut
open SuperSymmetry.SU5 SuperSymmetry.SU5.ChargeSpectrum
variable {n : ℕ} [NeZero n]

/-- A first hit has to occur. Records protected forever have no finite first hit. -/
def FirstHit (X : ChargeSpectrum (ZMod n)) (j : ℕ) : Prop :=
  X.YukawaGeneratesDangerousAtLevel j ∧
  ∀ i < j, ¬ X.YukawaGeneratesDangerousAtLevel i

/-- Both the universal implication and its optimality, with the formula expanded. -/
theorem sharp_cutoff (hn : 10 ≤ n) :
    let M := n / 2 - 1 - (if 5 ∣ n then 1 else 0)
    (∀ X : ChargeSpectrum (ZMod n), X.IsComplete →
      ((∃ j, X.YukawaGeneratesDangerousAtLevel j) ↔
       X.YukawaGeneratesDangerousAtLevel M)) ∧
    (∃ X : ChargeSpectrum (ZMod n), X.IsComplete ∧ ¬ X.IsPhenoConstrained ∧
      ∀ k, X.YukawaGeneratesDangerousAtLevel k ↔ M ≤ k) :=
  ⟨fun _ hc => upper hn hc, attain hn⟩

/-- Any intermediate restriction satisfied by the constructed witness retains the bound. -/
theorem greatest (hn : 10 ≤ n) (P : ChargeSpectrum (ZMod n) → Prop)
    (includeWitness : ∀ X, X.IsComplete → ¬ X.IsPhenoConstrained → P X) :
    IsGreatest {j : ℕ | ∃ X : ChargeSpectrum (ZMod n), X.IsComplete ∧ P X ∧ FirstHit X j}
      (cut n) := by
  obtain ⟨X,hX,hp,ht⟩ := attain hn
  constructor
  · exact ⟨X,hX,includeWitness X hX hp,(ht _).mpr le_rfl,
      fun i hi h => (Nat.not_le.mpr hi) ((ht i).mp h)⟩
  · rintro j ⟨Y,hY,_,hj,before⟩
    exact le_of_not_gt fun lt => before _ lt ((upper hn hY).mp ⟨j,hj⟩)

/-- Theorem 2, formulated as an exact maximum over the two domains. -/
theorem sharp_maximum (hn : 10 ≤ n) :
    let M := n / 2 - 1 - (if 5 ∣ n then 1 else 0)
    IsGreatest {j : ℕ | ∃ X : ChargeSpectrum (ZMod n), X.IsComplete ∧ FirstHit X j} M ∧
    IsGreatest {j : ℕ | ∃ X : ChargeSpectrum (ZMod n), X.IsComplete ∧
      ¬ X.IsPhenoConstrained ∧ FirstHit X j} M := by
  constructor
  · simpa only [true_and,cut] using greatest hn (fun _ => True) (by simp)
  · exact greatest hn (fun X => ¬ X.IsPhenoConstrained) (fun _ _ h => h)

open SuperSymmetry.SU5.PotentialTerm

/-- The intermediate domain in Theorem 2, imposing exactly the two direct Kähler tests. -/
theorem sharp_kahler (hn : 10 ≤ n) :
    IsGreatest {j : ℕ | ∃ X : ChargeSpectrum (ZMod n), X.IsComplete ∧
      (¬ X.AllowsTerm K1 ∧ ¬ X.AllowsTerm K2) ∧ FirstHit X j} (cut n) := by
  apply greatest hn
  intro X _ hx
  simp only [IsPhenoConstrained,not_or] at hx
  tauto

end Cut
