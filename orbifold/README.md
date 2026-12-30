# Checking the residual fourfold R symmetry against a specific orbifold

This note is a conditional analysis of the published data of R. Kappl et al., [String-derived MSSM vacua with residual R symmetries](https://arxiv.org/pdf/1012.4574v1), especially Table 3.1, Eqs. 3.2–3.12, Appendix D and Table E.2. It concerns the authors’ supersymmetric heterotic compactification with local unification structure. Treating it as a complete four-dimensional simple SU(5) model would be unwarranted.

## Inputs and replay

Run the three commands with Python 3.10 or newer and assertions enabled. All use only the standard library.

```sh
python3 verify_orbifold.py
python3 degree13.py
python3 flavors.py
```

Compare with checked.txt, degree13.txt and flavors.txt. All three programs share a transcription of charges, so a reviewer should independently compare charges.dat with pp. 22–23, especially the configuration labels in the last column. The scripts use integer sums and finite matching checks. These checks are separate from the Lean theorems.

In charges.dat, p stands for φ, t for δ, and b after a letter denotes the barred field. The two-character code after T identifies its twist sector. Rows with identical retained quantum numbers have been grouped. The continuous charge vector is ordered (anomalous, X, 1, 2, 3, 4, 5, 6), omitting Standard Model hypercharge because the tested visible structures already conserve it. The last column is the R label before reduction modulo four. The data retain the third localization number n3 used in Eq. 3.11. A zero is used for an absent index. The code checks that every printed R label here satisfies qX + R2 + 2n3 with the sector convention of Table E.2.

The VEV set in Eq. 3.2 has 14 φ fields, five x fields, four barred x fields and four y fields. These 27 species yield 20 distinct continuous charge vectors. Individual hidden multiplets can carry nonzero R charges. On the chosen branch the 14 singlets, six SU(2) contractions and 13 SU(3) composites of Eqs. D.1 and D.5 each have total R charge zero modulo four. This check does not solve the D- or F-flatness equations. The paper's argument counts independent conditions under assumptions on the superpotential. The VEV magnitudes and phases remain physical inputs.

## Heavy fields and triplet exchange

All 15 matter fields have R charge one and the superpotential has charge two. The six barred Higgs labels are (0,2,0,0,2,2), and the six unbarred labels are (0,2,0,2,0,0). Their allowed mass matrix separates into blocks of sizes 3 by 2 and 3 by 4. It has structural rank five. The printed leading terms allow a degree-five product in a five-row minor. The three triplets have labels (0,2,2), their antitriplets (2,0,0). Their mass matrix has structural rank three with a lowest determinant product of degree seven. In the uniform scaling limit below, two generic masses are of order ε and the third of order ε⁵ in cutoff units. A rank determined this way is an upper bound until the leading coefficients are known not to cancel.

For invertible triplet masses, write the bilinear as barred triplets times M times triplets. Each end of an exchange diagram needs an R-neutral triplet or antitriplet to couple to two matter fields. The only eligible indices are triplet 1 and antitriplets 2 or 3. The cofactor test finds zero in both connecting entries of the inverse. This reproduces the perturbative protection described below Eq. 3.5 to every order preserving this R symmetry.

After breaking, the same structural argument no longer suffices. If the old mass matrix is diag(a,B) with a scalar and a two-dimensional block, and a small correction b connects row 1 to columns 2 and 3, the formerly forbidden inverse entries become −a⁻¹ b B⁻¹ to first order. This follows by expanding the inverse at fixed nonsingular masses. Here b could carry an R-breaking factor of charge two. An actual calculation also needs the couplings at both vertices, possible corrections to them, and the other gauge charges. This exchange contribution need not obey the direct-operator degree bound below.

## A diagnostic for the top Yukawa coupling

Assume all nonzero VEVs in Eq. 3.2 scale as a common small ε times fixed, nonzero constants in cutoff units. Take perturbative direct couplings analytic at the origin with bounded coefficients. Keep the leading linear mass terms φ1 and φ4 in the indicated positions nonzero with coefficients bounded away from zero. Assume kinetic normalization and its inverse stay bounded. This is a test of a scaling regime. Fixed Fayet–Iliopoulos data might preclude taking that limit along actual vacua.

The R-neutral barred Higgs rows 1, 3 and 4 couple to columns 2 and 4 of Eq. 3.3. The matrix of lowest allowed VEV degrees from continuous charge conservation alone is

```text
1  1
1  3
3  5
```

This agrees with the printed powers. A subscript on φ labels an individual field of degree one. In particular the h̄4 row has no linear term. Higher analytic terms cannot lower these powers. The left null vector has components given by signed two-row minors. Their minimum degrees in order are 6, 4 and 2. The degree-two term in the last minor is uniquely proportional to −φ1φ4. Thus the light up-Higgs overlaps with h̄1, h̄3 and h̄4 are respectively O(ε⁴), O(ε²) and O(1). The last is generically dominant. Cancellations in the other minors only strengthen these upper bounds.

For the 33 up-type coupling the lowest Abelian degrees of q3 ū3 times those same Higgs labels are 0, 2 and 4. Witness products are respectively the empty product, φ1φ7 and φ7φ8φ9φ11. This includes h̄4 even though its Yukawa matrix is omitted from Eq. 3.7. Combining the minimum degrees with the overlaps gives the following entrywise upper powers for the direct up matrix in the published charge basis. Each entry is O(ε to the displayed power).

```text
2  2  1
2  2  1
1  1  4
```

In particular the 33 element is O(ε⁴), while the largest singular value is at most O(ε). The latter remains true under bounded changes to canonical normalization. This provides a test for any proposed unsuppressed gauge–top relation in the uniform limit. It does not rule out the published construction at finite VEVs. Nonuniform hierarchies, moduli-dependent coefficients, singular limits of kinetic terms or effects of removing massive modes can change this inference. A physical fit needs the actual light direction and the full couplings. Additional string rules may raise the displayed minimum degrees.

## The contribution in Eq. 3.8

Each expansion term has 13 VEV factors. For example take x4 times barred x5, six copies of φ11, one φ4, two φ7 and two φ9. Including q1 q1 q2 ℓ1, the resulting continuous vector is (−30,0,0,0,0,0,0,0) and the unreduced R sum is 8. Requiring this term to be invariant fixes the exponential's compensating charges to (+30,0,0,0,0,0,0,0) and R equal to 2 modulo four. The normalization here is inferred from the example. All 32 choices before combining repeated expansion terms give the same result.

**For that flavor, exactly one such compensator and nonnegative powers of the 27 fields, 13 is the minimum degree compatible with the eight Abelian equations.** To prove the lower bound it is legitimate to omit every other selection rule and allow arbitrary repetition. Form all charge sums of at most six fields including the zero sum. There are 118,460 distinct vectors. Any solution through degree 12 would split into two such sums whose total equals the required target. No such pair occurs. The printed degree-13 term supplies an upper witness for the charge equations. The main script works by exact degree. The second script independently forms unordered six-element products with zero padding and uses base 16,384 integer coordinates. Each coordinate of a possible charge discrepancy is strictly smaller than the base in absolute value, making equality testable exactly.

This minimum is specific to a direct analytic term and a chosen charge assignment. For q1 q1 q3 ℓ1 the Abelian minimum is 10, witnessed by φ4 φ7² φ9² φ11⁵. String selection and flavor contractions may forbid this alternative. A charge witness does not establish a nonzero amplitude. The exponent 13 cannot bound all proton-decay channels.

## Extending the comparison to all four charge classes

The program flavors.py checks every ordered QQQL and UUD E assignment, removing the cases with three identical quark doublets or two identical up-type antiquarks respectively. The latter operator is evaluated in the field order U, U, E, D. These lists can still contain related or zero operators. The field labels of families one and two agree. Replacing either family by family three shifts the continuous charges by the same vector for Q, U, E, L and D. Thus only the number of third-family fields matters for this particular charge test. For zero through three the minima are 13, 10, 13 and 12, respectively. The script rules out all smaller degrees by splitting each product nearly in half. It checks a singlet-only witness for each upper bound and the residual R charge. Several labels have identical charges, so different scripts can exhibit different witnesses.

## Scope of the source check

[Kappl, Nilles and Schmitz, arXiv:1411.5032](https://arxiv.org/pdf/1411.5032), §§2–5, analyze revised R rules for a different, Z6-II benchmark. Their conclusion identifies Z2 × Z2 as further work. This comparison does not revalidate the microscopic selection rules of the present example. A targeted search did not locate a specific erratum resolving the Higgs projection question. The tests here use the displayed 1012.4574v1 data unchanged. They establish conditional consequences, without claiming priority.
