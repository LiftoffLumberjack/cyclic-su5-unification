import Partition
import PairCounts
import Lifts

open Finset CyclicPairCounts
namespace SuperSymmetry.SU5.ChargeSpectrum
open PotentialTerm
variable {m n : ℕ} [NeZero n]

def projectedCount (m : ℕ) := (m - m.gcd 5) * (m - 2) + m.gcd 5 * m.gcd 2 - m
def weinbergCount (m : ℕ) := if 2 ∣ m then m - 2 * m.gcd 5 else 0

def ReachableW (x : ChargeSpectrum (ZMod n)) : Prop := x.Protected ∧ x.CanGenerate W3
def DirectW (x : ChargeSpectrum (ZMod n)) : Prop := x.Protected ∧ x.AllowsTerm W3

lemma ordinary_piece [NeZero m] (hm : m ∣ n) (p : ZMod m × ZMod m) :
    (#(piece hm (fun _ => True) p) : ℤ) = liftFactor (n/m) := by
  rw [← card_exactLifts hm (p.1+2*p.2) p.2]
  congr 2
  ext x
  simp only [piece,mem_records,exactLifts,mem_filter,mem_liftBlock,reduceCharge,true_and,and_comm]

lemma count_protected (n : ℕ) [NeZero n] :
    (#(records n Protected) : ℤ) =
      ∑ m ∈ n.divisors, (projectedCount m : ℤ) * liftFactor (n/m) := by
  refine assemble Protected (fun _ => True) (fun _ h => h.1) goodPairs projectedCount
    liftFactor card_goodPairs ?_ (fun _ _ hm p _ => ordinary_piece hm p)
  intro m _ hm x hg b t hp
  rw [protected_iff x hm hg b t hp]
  simp [Four,goodPairs]

lemma count_reachable (n : ℕ) [NeZero n] :
    (#(records n ReachableW) : ℤ) =
      ∑ m ∈ n.divisors, (weinbergCount m : ℤ) * liftFactor (n/m) := by
  refine assemble ReachableW (fun _ => True) (fun _ h => h.1.1) weinbergPairs weinbergCount
    liftFactor card_weinbergPairs ?_ (fun _ _ hm p _ => ordinary_piece hm p)
  intro m _ hm x hg b t hp
  rw [ReachableW,protected_iff x hm hg b t hp,weinberg_iff x hm hg b t hp]
  simp [Four,weinbergPairs,goodPairs]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
lemma protected_twelve : (records 12 Protected).card = 2340 := by
  apply Int.ofNat_inj.mp
  rw [count_protected]
  rw [show Nat.divisors 12 = {1,2,3,4,6,12} by decide]
  norm_num [projectedCount,weinbergCount]
  norm_num [liftFactor,show Nat.divisors 3 = {1,3} by decide,show Nat.divisors 2 = {1,2} by decide]
  norm_num [ArithmeticFunction.moebius_apply_prime Nat.prime_two,
    ArithmeticFunction.moebius_apply_prime Nat.prime_three]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
lemma reachable_twelve : (records 12 ReachableW).card = 1002 := by
  apply Int.ofNat_inj.mp
  rw [count_reachable]
  rw [show Nat.divisors 12 = {1,2,3,4,6,12} by decide]
  norm_num [projectedCount,weinbergCount]
  norm_num [liftFactor,show Nat.divisors 3 = {1,3} by decide,show Nat.divisors 2 = {1,2} by decide]
  norm_num [ArithmeticFunction.moebius_apply_prime Nat.prime_two,
    ArithmeticFunction.moebius_apply_prime Nat.prime_three]

end SuperSymmetry.SU5.ChargeSpectrum
