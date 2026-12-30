import WDirect
open Finset CyclicPairCounts
namespace SuperSymmetry.SU5.ChargeSpectrum
open PotentialTerm

lemma direct_implies_reachable {n : ℕ} [NeZero n] (x : ChargeSpectrum (ZMod n))
    (hd : x.AllowsTerm W3) : x.CanGenerate W3 :=
  ⟨0, allowsTerm_iff_zero_mem_ofPotentialTerm'.mp hd, x.reachesZero⟩

lemma count_direct (n : ℕ) [NeZero n] :
    (#(records n DirectW) : ℤ) =
      ∑ m ∈ n.divisors, (weinbergCount m : ℤ) * directFactor (n/m) := by
  refine assemble DirectW (fun x => x.AllowsTerm W3) (fun _ h => h.1.1)
    weinbergPairs weinbergCount directFactor card_weinbergPairs ?_ ?_
  · intro m _ hm x hg b t hp
    rw [DirectW,protected_iff x hm hg b t hp]
    have haux : x.AllowsTerm W3 → 2*b=0 :=
      fun h => (x.weinberg_iff hm hg b t hp).mp (direct_implies_reachable x h)
    simp only [weinbergPairs,goodPairs,mem_filter,mem_univ,true_and,Four]
    tauto
  · intro m _ hm p hp
    obtain ⟨b,t⟩ := p
    simp [weinbergPairs,goodPairs] at hp
    rw [← card_exactDirectLifts hm (b+2*t) t (by grind) (by grind)]
    congr 2
    ext x
    simp only [piece,mem_records,exactLifts,mem_filter,mem_liftBlock,reduceCharge]
    tauto

lemma direct_twelve : (records 12 DirectW).card = 682 := by
  apply Int.ofNat_inj.mp
  rw [count_direct]
  rw [show Nat.divisors 12 = {1,2,3,4,6,12} by decide]
  norm_num [weinbergCount]
  norm_num [directFactor,show Nat.divisors 3 = {1,3} by decide,show Nat.divisors 2 = {1,2} by decide]
  norm_num [ArithmeticFunction.moebius_apply_prime Nat.prime_three]
end SuperSymmetry.SU5.ChargeSpectrum
