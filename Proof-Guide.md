# The sharp cutoff in Lean

The two statements in [Sharp.lean](lean/Sharp.lean) answer different questions. In each, n is any natural number at least ten. The `NeZero n` instance is required by the cyclic types and follows from that lower bound.

- `Cut.sharp_cutoff` gives a stopping test. For every complete spectrum, a dangerous hit at some finite depth is equivalent to one by the stated cutoff. A complete witness passes every smaller depth and hits at every depth from the cutoff onward.
- `Cut.sharp_maximum` gives the exact greatest finite first depth. It covers all complete records and also the restricted set passing all initial exclusions. A record protected forever has no first hit, so it contributes no artificial value to the maximum.

For both statements the cutoff is

$$M(n)=\lfloor n/2\rfloor-1-\mathbf{1}_{5\mid n}.$$

`Cut.sharp_kahler` covers exactly the intermediate restriction that both Kähler terms are forbidden directly. [SharpTop.lean](lean/SharpTop.lean) proves `Cut.sharp_top` on orders coprime to five. There the same maximum occurs even when the top Yukawa must be directly neutral. The top refinement makes no assertion of equality at multiples of five.

## What to inspect

Start with the actual theorem types at the end of the two files. Read `FirstHit`, `WithTop` and `cut`. Each hit uses `ChargeSpectrum.YukawaGeneratesDangerousAtLevel` from the pinned [Physlib implementation](https://github.com/leanprover-community/physlib/tree/b0285e50a1a074bc7e65040a1772118d915379a3/Physlib/Particles/SuperSymmetry/SU5/ChargeSpectrum). The operator list is in PhenoConstrained.lean, its monomial expansion in OfPotentialTerm.lean and the insertion predicate in Yukawa.lean. Inspect the sign of the up-Higgs charge and the use of repeated labels. First minimize over the six excluded superpotential targets together. A single target can occur later.

## Proof map

The paper uses Kneser’s addition theorem. The Lean argument instead works directly with finite sets. Both proofs use the charge identities in Section 3. The eight files below add the proof to the earlier project. Their auxiliary predicates have namespace `Cut`.

| Module | Point to check |
| --- | --- |
| [Growth](lean/Growth.lean) | `hit` identifies an intersection of two supports with the original Physlib predicate. `more` and `grow` prove expansion by at least two, assuming two distinct nonzero source charges and an eventual residue still missing after the step. |
| [Holes](lean/Holes.lean) | `pair` obtains the target identities from a subrecord. `four` proves that survival through at least two steps under the two-source hypothesis leaves at least four holes. The proof uses mixed choices of matter labels. |
| [Shape](lean/Shape.lean) | `shape` shows a counterexample with two nonzero sources would have odd order divisible by five and a three-element arithmetic progression of sources including zero. `fullOfRich` proves that one is reachable. |
| [Interval](lean/Interval.lean) | `doubleImpossible` and `centeredImpossible` rule out both progressions. `lineImpossible` covers a single generator of the whole group, including the small endpoints 10 and 15. |
| [Upper](lean/Upper.lean) | `indexTwo` and `properImpossible` handle a proper generated subgroup via the prior stopping lemma in [Bound](lean/Bound.lean). `upper` combines all cases. |
| [Lower](lean/Lower.lean) | `parameter` solves the charge relation. `exampleAt` checks the exact depth and the initial exclusions. `attain` provides a witness for every order. |
| [Sharp](lean/Sharp.lean) | Combines universal bound and witness. `greatest` transfers the result to restrictions satisfied by every complete record passing the initial exclusions. |
| [SharpTop](lean/SharpTop.lean) | Gives separate odd and even witnesses for direct top permission. |

### Why growth by two holds

Write B for the current support and C for the next. Suppose C adds only one point w. For every nonzero source y, the predecessor w−y must lie in B. Otherwise adding y maps B into B, so by finiteness it permutes B. Addition commutes, so it would map C into C as well. It would fix the sole new point, which is impossible for nonzero y. Now choose another nonzero source t distinct from y. The point w−t+y belongs to C and differs from w, so it lies in B. Adding t puts w+y in C. Thus C is closed under all sources. This contradicts the existence of a reachable residue outside C.

### Why three missing residues cannot suffice

Fix labels as in the paper and let the three distinct missing residues be x, y and x+y. The complements s−x and s−y must also be among those three, while s is reachable in at most two steps. The possibilities in `forced` determine s uniquely at fixed x,y. Varying a single ten label inside the mixed three-ten terms forces the ten set to be a singleton. The beta and W4 terms and the mixed target restrictions force the five-bar set to be a singleton as well. The remaining Λ constraint forces either the top or bottom source to be zero, contradicting the two-source hypothesis.

## Replaying and auditing

Run `python3 verify.py` from the extracted project directory. The [README](README.md) lists dependencies and the prepared-checkout alternative. The verifier compiles the whole project into a fresh directory, audits the names in [Audit.lean](lean/Audit.lean), then invokes Lean’s kernel replay tool on every listed local module. The last lines of [the log](evidence/lean.txt) show the new axiom reports and the replay result.

A separate exact enumeration through order 21 and witness tests through order 100,000 check the examples. The Lean proof takes no external table, simulation or numerical bound as input. Its fixed finite algebra checks modulo two and five use kernel reduction. External physical applicability, authorship, priority and the separate paper argument remain outside this verification.
