# Computational review of the ordinary cyclic test

This independent implementation was written as an internal check in the same AI-assisted project. It is not external peer review. The expected results and descriptions of the other methods were known beforehand. Neither earlier implementation is imported or executed. The optional comparison reads two result tables after enumeration.

Use Python 3.10 or newer. From this folder, run

```sh
python3 -B check.py --through 21 --write .
python3 -B sharp_check.py
```

For a quick run through order twelve, use `python3 -B check.py`. To compare row-by-row against the two earlier outputs, add `--compare PATH`, where PATH contains `survivors.csv` and `direct.csv`. The recorded run includes that comparison. The full command rewrites `exceptions.csv` and `totals.csv`. Run it before the sharpness check to reproduce all twelve orders 10 through 21.

## Method

The operator list was inspected in Physlib revision b0285e50a1a074bc7e65040a1772118d915379a3 under `Physlib/Particles/SuperSymmetry/SU5/ChargeSpectrum`. The relevant declarations are `ofPotentialTerm'`, `ofYukawaTermsNSum`, `phenoConstrainingChargesSP`, `IsPhenoConstrained`, `IsComplete` and `ZModCharges`. The independent computation uses the physical up-Higgs charge h, stored in the results as u = −h.

The algorithm enumerates the entire nonempty ten-set T first. It tests the terms available before any five-bar label is added. It then grows the five-bar set F in increasing order, so each nonempty subset has a unique path. At each node it updates the available source graph with all new bottom terms and checks every old target again. All new targets are added, including all pairs of the new label with itself and with earlier labels. Every rejected node already contains a specific violation. Adding further matter labels cannot remove the violation. The search uses no gcd or projected-pair formula for pruning. The total counts derived from formulas are evaluated separately.

The distance calculation reverses the physical edges that add a compensating singlet charge. Breadth-first search from zero gives the shortest path from each would-be target back to zero. K1 and K2 are direct checks only. The support suffices since the question asks whether at least one realization exists. Repetitions in a term and repetitions of the same insertion are allowed.

## Findings and limitations

- Both previous record files agree for all 2,728 four-step survivors of sizes one through twelve. The twelve exceptional tuples in `Twelve.lean` match exactly. All three infinite-order counting formulas agree with this finite search through size 21.
- The column `w3reachable` in the earlier C++ result is conditioned on protection. All twelve exceptions actually permit W3 eventually. Eight first permit W3 at depth three, before their first dangerous hit at five. Four first permit W3 at depth ten, after their first dangerous hit at five. None permits it directly. This distinction matters when interpreting a zero in that column.
- Among the 2,340 protected records of order 12, W3 is allowed at depth zero for 682, first at one for 284, first at two for 36, and never for 1,338.
- `Sharp-bound.md` gives a separate hand proof. `sharp_check.py` verifies its lower-bound families through size 100,000 using the monomial charges directly. It enumerates sizes 10 and 11 at cutoff two because the four-step results omit the extremizers at these sizes. For sizes 12 through 21 it uses the maximum finite depth recorded by the independent enumeration. These finite tests cannot certify the general statement on their own.
- The scope is the written ordinary cyclic charge rule. Neither equivalence under a change of generator, physical availability of compensators, nor actual operator coefficients are inferred. Neither running this script nor reading this note checks a Lean kernel proof.
