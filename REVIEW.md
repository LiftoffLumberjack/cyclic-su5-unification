# Independent review brief

First compare the specification of Theorem 2 in [the preprint](manuscript/Cyclic-SU5.pdf) with the theorem types in [Sharp.lean](lean/Sharp.lean), then check the Lean proof and the separate hand argument. The [proof guide](Proof-Guide.md) maps the two arguments. An independent reader can use Section 2 as the specification and derive the maximum before reading Section 3. For a blind numerical check, avoid the output tables and implement directly from the monomial list.

## What can be verified

The following are short declaration names. The exact namespaces and audit list appear in [lean/Audit.lean](lean/Audit.lean). Review the statements and definitions as well as the replay result.

| Paper | Check | Where to start |
| --- | --- | --- |
| Section 2 and Lemma 1 | Reachability, the subgroup bound, single-target sharpness | Orders, ChargeIndex and Bound. Search for `reaches_iff`, `reaches_iff_bound`, `protected_iff_bound` and `mu_bound_sharp`. |
| Theorem 2 and Corollary 3 | Maximum of the first hit across all six targets and direct-top witnesses at orders coprime to five | Conventional proof in Section 3, [alternate exposition](review/Sharp-bound.md), finite tests in [sharp_check.py](review/sharp_check.py). Lean proves the full inequality, attainment and the direct-top refinement in `Cut.sharp_maximum`, `Cut.sharp_kahler` and `Cut.sharp_top`. |
| End of Section 3 | Delayed failure at arbitrarily large depth even with a direct top term | Delay and Exceptions, `delay_iff` and `arbitrary_with_top`. |
| Theorem 4 and Corollary 5 | Projection, three divisor sums, existence and strict gap | Criterion, PairCounts, Lifts, Totals, WDirect, DirectTotal, Existence and Strict. Look up `protected_iff`, `count_protected`, `count_reachable`, `count_direct`, `exists_all_iff`, `strict_gap_iff`. |
| Theorem 6 | Equality at all smaller orders, exact set difference at 12, first hit at five, direct top subset | Small, Twelve, Exceptions. Read `agree_below_twelve`, `exact_rows`, `split_twelve`, `disjoint_twelve`, `count_delayed_twelve`, `top_count` and `direct_split`. |
| Table 1 | Tuple list and additional computed columns | The tuples and failure at five have formal proofs. Check the operator names and first Weinberg depths using [exceptions.csv](review/exceptions.csv) and fresh enumeration. |
| Separate model note | Field labels, allowed charges, explicit tests of the scaling assumptions and numerical constraints | Start from the primary sources on its last page. The detailed model calculations lie outside Lean. |

## Mathematical checks worth attempting

1. Check the sign of the stored up-Higgs label against the pinned Physlib code. A source charge contributes its negative as a compensator. Include repeated labels, unequal top labels, and depth zero. Only the two direct Kähler terms receive a separate test. Verify that the six-term union is taken before minimizing. An individual target can take longer.
2. For any complete record choose one five-bar and one ten label. The six specialized targets belong to the target union for the full record. Keep the full source set in the upper bound. A proof that silently assumes the chosen singleton eventually fails could miss a case.
3. Test the stabilizer argument in the quotient. Check the growth of intermediate sumsets, the collision of two unordered pair sums and the configurations containing a difference of order two. Verify the endpoints separately for orders 10 and 15. Check that rescaling by a unit preserves the field identities.
4. At multiples of five, test every use of `5t = 2A+B−x−y`. Confirm that the lower-bound witnesses have nonzero direct Kähler charges. The direct-top corollary does not assert sharpness under that restriction when five divides the order.
5. In the counting argument, reproduce the odd-divisor condition for the direct Weinberg term, including the fixed point of the reflection on an odd fiber. Verify the Möbius inversion over the actual source gcd. The formulas count labeled records before any equivalence by automorphism.
6. Try to add a second matter label to each exceptional singleton without exposing an earlier hit. Compare the result with `no_extra_F` and `no_extra_T`. In the C++ output the W3 flag is conditioned on protection. Determine W3 independently for the excluded exceptions.

### One record to check by hand

Use order 12 with `(d,u,F,T) = (1,8,{5},{4})`. The two source residues are 0 and 10, so depths zero through five first supply 0, 10, 8, 6, 4 and 2. The six targets in the order μ, β, Λ, W1, W2, W4 are 5, 9, 2, 5, 1, 2. Thus Λ and W4 appear first at five. The Weinberg charge is 6, first reached at three. Direct top permission holds. This example is a quick sign check before comparing entire tables.

## Physics checks worth attempting

Please re-enter Table E.2 from the source before comparing with the bundled transcription. Verify the hidden contractions, normalization of the single breaking factor and the shared family shift. Check the left null vector of the barred Higgs block against the printed matrix, including the omitted coupling to the fourth barred Higgs label. Identify which assumptions could change under finite or unequal field values. Distinguish Abelian neutrality from string selection rules and nonzero amplitudes. Try to reproduce the neutrino examples without choosing texture relations beyond the stated masks. The quoted 16.78 meV envelope assumes inverted ordering and the specified marginal parameter box. Its experimental interpretation assumes light Majorana exchange.

## What to send back

Record the package or commit reviewed, operating system, compiler and Lean versions, commands run, and the exact statement or page checked. For a counterexample include n, d, u, F, T, the full source set, first target and depth. For a transcription discrepancy include the source page, field and charge column. Separate successful replays from independent derivations. Report relevant prior literature even if all calculations agree.
