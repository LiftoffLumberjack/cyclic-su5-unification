# Sharp insertion bounds and exact counts for cyclic SU(5) charge spectra

[Read the paper](manuscript/Cyclic-SU5.pdf) · [Inspect the theorem](lean/Sharp.lean) · [Replay a single file](standalone/SharpCutoff.lean) · [Review the proof](Proof-Guide.md)

How many insertions can pass before the first excluded interaction becomes allowed? For the six superpotential targets in Physlib's ordinary cyclic SU(5) charge test, the exact largest finite first depth at each order n ≥ 10 is

$$M(n)=\lfloor n/2\rfloor-1-\mathbf{1}_{5\mid n}.$$

The final term subtracts one when five divides the order. The maximum is attained, including when both direct Kähler exclusions are imposed. For orders coprime to five the same maximum holds with a direct top Yukawa. This concerns the first hit across the six targets together. Individual terms can take longer.

At order 12 the four-insertion test leaves 2,352 labeled records. Twelve of these first fail at depth five. Four of the twelve still have a direct top coupling. The remaining 2,340 avoid all six targets at every depth. The bounded test and the unrestricted one ask different questions.

## Verification and scope

[Lean 4.37.1 kernel replay](evidence/lean.txt) covers 30 local modules. The audit checks the axiom dependencies of 179 declarations. [The formal proof](Proof-Guide.md) uses an elementary growth argument. Section 3 of the paper gives a separate argument using Kneser's theorem. Read [the review questions](REVIEW.md) to check the specification and investigate prior work. Independent reviews and corrections are welcome.

The result concerns charge assignments under specified selection rules. It does not establish a unified theory or predict actual decay rates. The separate [model study](manuscript/Z4R-Model-Study.pdf) is an exploratory calculation outside the formal proof.

**Contributions.** Payden Miller initiated and directed the project. OpenAI Codex developed the arguments, formalization, numerical checks and prose. All checks reported here were performed within the project. No independent peer review or endorsement by Physlib or the original model authors is claimed.

## Focused replay of Theorem 2 and Corollary 3

[SharpCutoff.lean](standalone/SharpCutoff.lean) is a single-file version with all local prerequisites included. It imports Mathlib and Physlib only. The [standalone log](evidence/standalone.txt) records its hash, the actual statements printed by Lean, axiom reports and kernel replay. This file and the modular version declare the same names. Compile them separately.

To check the one-file version in an already prepared, pinned Physlib project, copy SharpCutoff.lean alone into the root of that checkout. From the checkout run

```sh
lake env lean -DwarningAsError=true -o SharpCutoff.olean SharpCutoff.lean
LEAN_PATH=".:$(lake env printenv LEAN_PATH)" leanchecker --verbose SharpCutoff
```

An exit code of zero indicates success. To reconstruct the single file from the modules without altering any proof, use `python3 standalone/assemble.py` from the extracted package root. For a new checkout the full replay command below automates dependency setup. It tests the modular sources. The standalone file is an alternative entry point.

## Running the checks

Unpack the ZIP. Run the following from the directory containing this file, keeping the input files unchanged and Python assertions enabled. Use Linux or a comparable POSIX environment. The recorded numerical runs used Python 3.12.16, GNU C++ 14.2.0 and NumPy 2.3.5. The mathematics scripts need Python 3.10+ and its standard library. The shell checks use sh, cmp, mktemp and a C++17 compiler with optimization. Set CXX to the compiler executable if needed.

```sh
sha256sum -c SHA256SUMS
python3 check_tables.py
sh crosscheck.sh
FULL=1 sh crosscheck.sh
```

On macOS, `shasum -a 256 -c SHA256SUMS` performs the integrity check. The hashes detect changes relative to the enclosed manifest. The manifest is unsigned. The second command checks the exception table against the CSV and the Lean tuple list and compares the Lean sources with their logged hashes. It does not recompile them.

The short run regenerates five output files and compares them byte for byte. A separately written search compares all 2,728 surviving records through order 12. It recomputes the extrema at 10 and 11, uses the saved table at 12–21 and checks explicit attaining examples through 100,000. The full run also reconstructs the table through order 21. Both finish with `Mathematical checks passed.` The search enumerates with pruning, explained in [review/Review.md](review/Review.md). The full reference log is [evidence/counts.txt](evidence/counts.txt).

## Formal replay

Install Git and the official Lean 4.37.1 toolchain with Lake and leanchecker, for example via elan. The default command requires network access to GitHub and the Mathlib cache and space for a temporary build. Use a clean environment when evaluating a third-party proof package.

```sh
python3 verify.py
```

The verifier checks out [Physlib at b0285e50a1a074bc7e65040a1772118d915379a3](https://github.com/leanprover-community/physlib/tree/b0285e50a1a074bc7e65040a1772118d915379a3) and fetches the dependency revisions locked in its Lake manifest. It checks 17 upstream file hashes and the toolchain commit, uses Mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`, builds the Map and ZMod dependencies and compiles all local proofs with warnings treated as errors. It inspects 179 named declarations for axiom dependencies, allowing only propext, Classical.choice and Quot.sound. It then runs leanchecker on the 30 local proof modules against the imported environment.

Expected final line is `Verified 30 proof modules. Kernel replay succeeded.` The [recorded run](evidence/lean.txt) used the prepared pinned checkout with fresh local builds. It includes every local source hash and the audit report. Cached dependencies and the Lean toolchain are trusted inputs. The local replay does not reconstruct the entire upstream library from first principles.

For a prepared checkout use `python3 verify.py --physlib /path/to/physlib`. Keep Git metadata and pinned dependencies in .lake/packages, with the Mathlib cache and upstream modules already built. The path must point to the exact revision above. For an independent run, prefer a fresh checkout.

## Model calculations

Use Python with NumPy. If necessary, install NumPy in a separate environment. The input values are stored locally. Run

```sh
sh modelcheck.sh
```

Expected final line is `Physical benchmark calculations passed.` Compare [evidence/model.txt](evidence/model.txt). Finite charge searches use integer arithmetic. The neutrino and lifetime examples use floating point and compare formatted results with CSV snapshots. Check platform rounding first if the last printed digit differs. The sources and assumptions are documented in [orbifold/README.md](orbifold/README.md) and [phenomenology/README.md](phenomenology/README.md).

## Contents and limits

| Directory | Contents |
| --- | --- |
| manuscript | Two PDFs and their standalone LaTeX sources. Run pdflatex on each source twice or until references settle, using the standard AMS, geometry, microtype, booktabs, fancyhdr, xcolor and hyperref packages. |
| lean | Local formal proofs plus Audit.lean. The build order appears in modules.txt. |
| numeric | Python and C++ tests of labeled records and benchmark examples. The file physlib_small.csv is a comparison input. |
| review | Independently implemented internal enumeration, auxiliary hand proof, test scripts and output tables. |
| orbifold | Transcribed field labels and charge checks for the Kappl et al. model. |
| phenomenology | Oscillation and proton-lifetime inputs, examples and checks of derived constraints. |
| evidence | Recorded numerical and formal runs. |

Lean verifies the general sharp maximum in Theorem 2 and the direct-top statement in Corollary 3. Its growth argument differs from the Kneser-based proof in the paper. The interpretation of the charge rules, transcription of external model inputs, the paper’s separate hand derivation and the literature comparison remain subjects for independent review. An allowed charge combination need not have a nonzero coefficient in a physical theory.
