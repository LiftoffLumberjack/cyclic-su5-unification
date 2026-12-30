# What the residual symmetry can predict

This supplementary analysis takes the published charge table and reported ranks as inputs. All numerical examples and algebra below are independent of the Lean counting theorems. The quantities constrained by data are the low-energy mass matrix and a sum of decay amplitudes. The benchmark does not specify their numerical coefficients.

## Replay

Use Python 3.10 or newer with NumPy. The run recorded here used NumPy 2.3.5. From this folder run `python3 constraints.py`. It checks the field masks, matrix ranks, complex mass reconstruction and four CSV snapshots to eleven significant figures. The optional `--write` flag regenerates those files. No downloads or random numbers are used. The final digits are for reproducibility only.

## A charged-singlet split in the published model

[Kappl et al., §3, Tables 3.1 and E.2](https://arxiv.org/pdf/1012.4574) give the original benchmark, including its specific orbifold selection rules. The last charge column of Table E.2 on printed pages 22–23 is transcribed for the eleven odd singlets in `inputs.json`. Reducing each entry modulo four gives nine fields of charge one and two of charge three. The latter are the two barred fields. Their bar is a label.

With light Higgs charge zero, lepton charge one and superpotential charge two, a Yukawa entry requires a charge-one singlet. A Majorana entry requires equal charges among the odd singlets. Thus the R-preserving masks are

$$
D=(D_9\quad 0_{3\times 2}),\qquad M_R=\operatorname{diag}(M_9,M_2).
$$

There are 27 allowed Dirac positions and 48 independent symmetric Majorana positions. The paper reports ranks 3 and 11, respectively. At leading order in a type-I seesaw the charge-three pair has no direct light-neutrino contribution. Symmetry breaking, kinetic mixing that violates this symmetry, or additional operators could change this conclusion.

## Constructive check of non-uniqueness

Work in the charged-lepton mass basis. The light Majorana matrix for three light states is $m_\nu=-D M_R^{-1} D^T$. For any unitary mixing matrix $U$ and any nonnegative diagonal mass matrix $m$, take $M_R=M I_{11}$ with $M>0$ and

$$
D=i\sqrt{M}\, U^*\left[\sqrt m\quad b I_3\quad i b I_3\quad 0_{3\times2}\right].
$$

Here $b$ is real, positive and has units of square root of mass. The last two nonzero blocks cancel in $D D^T$ since the transpose does not conjugate the imaginary unit. They make $D$ full row rank even for singular $m$. Consequently $U^T m_\nu U=m$. The cancellation is an existence argument and need not be natural or radiatively stable. For the examples we choose a common heavy scale of $10^{14}$ GeV and $b=\sqrt{\max m_i}$. Neither is a measurement. The calculation checks four examples, two orderings at lightest masses zero and 10 meV. It sets the two Majorana phases to zero in the matrix examples and varies them freely for the separate double-beta intervals.

This construction demonstrates freedom under the residual symmetry and rank conditions alone. The actual orbifold can constrain the entries further. No fit of the string vacuum or derivation of its coefficients has been made. For standard seesaw relations and reconstruction freedom see [PDG 2026, §14.2 and §14.9](https://pdg.lbl.gov/2026/reviews/rpp2026-rev-neutrino-mixing.pdf) and [Casas and Ibarra, §2](https://arxiv.org/pdf/hep-ph/0103065).

## Measurable consequences and assumptions

The central oscillation inputs come from the [December 2026 global fit, Table I](https://arxiv.org/pdf/2612.18488). We give both orderings using the separate local minima. NO denotes normal ordering and IO denotes inverted ordering. These central inputs are illustrative point estimates. The [JUNO 207.2-day analysis](https://arxiv.org/pdf/2609.37895) supplies a separate mass-splitting check including its Daya Bay constraint. The two calculations share data and must not be combined as independent likelihoods.

Let $s=\Delta m^2_{21}$ and $d=|\Delta m^2_{31}|$, with lightest mass $t$. For NO, the squared masses are $t^2+(0,s,d)$. For IO they are $t^2+(d,d+s,0)$. In the standard three-neutrino approximation,

$$
m_\beta^2=\sum_i |U_{ei}|^2m_i^2,\qquad
m_{\beta\beta}=\left|\sum_i U_{ei}^2m_i\right|.
$$

For free Majorana phases and lengths $r_i=|U_{ei}|^2m_i$, the exact interval is $[\max(0,2\max r_i-\sum r_i),\sum r_i]$ by the triangle inequality and attainable angle choices.

| Local fit at $t=0$ | Minimum sum, meV | $m_\beta$, meV | $m_{\beta\beta}$ range, meV |
| --- | ---: | ---: | ---: |
| NO | 58.67 | 8.80 | 1.45–3.66 |
| IO | 99.54 | 49.07 | 18.78–48.52 |

For IO set $x=\sin^2\theta_{12}$, $y=\sin^2\theta_{13}$, and $a=(1-y)(1-x-x\sqrt{1+s/d})$. Since $m_2/m_1\le\sqrt{1+s/d}$ and $a>y$, the following lower envelope holds for every lightest mass and every phase.

$$
m_{\beta\beta}\ge a\sqrt{d+t^2}-yt\ge\sqrt{d(a^2-y^2)}.
$$

The last step minimizes the first expression over $t\ge0$. The bound weakens as $d$ decreases or $s,x,y$ increase. Taking these endpoints in the listed marginal three-standard-deviation IO intervals gives **16.78 meV**. This rectangular envelope has no joint confidence-level interpretation. It applies to the standard light-Majorana exchange interpretation. An experimental ceiling below this envelope across nuclear uncertainties would challenge that interpretation for IO within the assumed intervals. It would leave NO open.

[KATRIN](https://arxiv.org/abs/2406.13516) reports $m_\beta<0.45$ eV at 90% confidence. [KamLAND-Zen](https://pubmed.ncbi.nlm.nih.gov/41557375/) reports a xenon-136 half-life above $3.8\times10^{26}$ years at 90% confidence, translating to upper limits of 28–122 meV with different nuclear calculations. Neither excludes both example orderings. Extra sources of lepton-number violation can alter the interpretation.

For a pure tree-level seesaw at one scale, write $D_9=v_0\sin\beta\,Y_9$, $v_0^2=1/(2\sqrt{2}G_F)$, and let $M_{\min}$ be the smallest singular value of the active block $M_9$. Submultiplicativity of the spectral norm gives

$$
\frac{M_{\min}}{\|Y_9\|_2^2\sin^2\beta}\le\frac{v_0^2}{m_{\max}}.
$$

Using the minimum allowed heaviest mass at the two central fits gives ceilings $6.055\times10^{14}$ GeV (NO) and $6.045\times10^{14}$ GeV (IO). The final column of `constraints.csv` gives the reciprocal, a lower bound on $\sin^2\beta\,\|Y_9 M_9^{-1}Y_9^T\|_2$. These are necessary conditions on combinations. Applying them to a high-scale realization requires renormalization and threshold matching.

## A constraint on proton decay

The [Super-Kamiokande published limit](https://arxiv.org/pdf/1408.1195) tabulated in [PDG 2026, mode 19](https://pdg.lbl.gov/2026/listings/rpp2026-list-p.pdf) is $\tau/B(p\to K^+\bar\nu)>5.9\times10^{33}$ years at 90% confidence. The analysis uses this published reference limit. Neglecting neutrino masses, in the [Aoki et al. Eq. 1 convention](https://arxiv.org/pdf/1705.01338),

$$
\Gamma_K=\frac{m_p}{32\pi}(1-m_K^2/m_p^2)^2\sum_j |A_j|^2,
\qquad A_j=\sum_I C_{Ij} W_0^I.
$$

Sum amplitudes coherently within a final state. The index $j$ labels orthogonal invisible final states. The low-energy dimension-six Wilson coefficients have units GeV$^{-2}$ and the matched hadronic form factors have units GeV$^2$. At that reference limit, the width must be below $3.54\times10^{-66}$ GeV and the dimensionless amplitude norm below $2.69\times10^{-32}$. A model can be tested by comparing its fully matched amplitude norm to this threshold. No separate constraint on each interfering term follows.

Kappl et al. Eq. 3.8 gives one example containing thirteen singlet factors. Let $M_*$ be the suppression scale, $A$ the unknown dimensionless prefactor for this specific contraction, and let every singlet magnitude or hidden-vector norm be at most $\epsilon M_*$. The leading mixed pair contributes at most $2\epsilon^2$ in normalized units. The cubed doublet product contributes at most $(2\epsilon^2)^3$, the three single powers at most $\epsilon^3$ and the last doublet product at most $2\epsilon^2$. Hence

$$
|C^{(3.8)}_5|\le \frac{|A e^{-aS}|}{M_*}\,32\epsilon^{13}.
$$

The four choices in `singlets.csv` illustrate sensitivity only. This bound covers a single polynomial contraction under a common normalization. Other flavor terms, other contractions, different compensators and inverse heavy masses may evade it. A dimension-five superpotential coefficient in GeV$^{-1}$ cannot be compared directly with the dimensionless experimental bound. Flavor rotations, heavy-particle matching, supersymmetric dressing, running, hadronic matrix elements and interference must be supplied. The original model describes its hidden SUSY-breaking sector as tentative in §3 near Eq. 3.10. A unique proton lifetime cannot be assigned.

Masses and constants are from the [PDG proton listing](https://pdg.lbl.gov/2026/listings/rpp2026-list-p.pdf), [charged kaon listing](https://pdg.lbl.gov/2026/listings/rpp2026-list-K-plus-minus.pdf), [physical constants](https://pdg.lbl.gov/2026/reviews/rpp2026-rev-phys-constants.pdf) and [JPL Julian-year convention](https://ssd.jpl.nasa.gov/astro_par.html). The conversion is $\Gamma=\hbar/\tau$.
