# Divided flows and Halperin's conjecture for seven generators

[Qian Peng](https://orcid.org/0009-0009-2486-2485) (corresponding author, [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au)) and [Peiwei Wu](https://orcid.org/0009-0008-3096-1669)

**4.1.0** · **2026-12-14** · [Manuscript](main.pdf) · [Source](main.tex) · [Repository](https://github.com/zxcipo753/halperin-conjecture-four-generators-negative-derivations) · [Citation](CITATION.cff) · [Preprint metadata](.zenodo.json)

## Results

Let $R=K[x_1,\ldots,x_n]$ have positive integer weights $w_i$ over a field of characteristic zero. Suppose $A=R/(f_1,\ldots,f_n)$ is finite-dimensional and the equations are homogeneous of degrees $0<e_1\le\cdots\le e_n$. Write $W=\max_i w_i$ and $\ell=\#\{i:w_i<W\}$, counting generators with multiplicity. Ties and linear terms are allowed.

**Theorem 1.** If $n\le7$, then $\operatorname{Der}_{<0}(A)=0$. This includes positive rational and real weights. For a given nonzero homogeneous derivation, the finitely many weight equalities for its lift, the equations and the gradient identities admit a rational solution preserving the strict inequalities. Clearing denominators reduces the question to integer weights.

**Theorem 2.** In any rank, $\ell\le4$ implies $\operatorname{Der}_{<0}(A)=0$.

**Theorem 3.** Let $k>0$ and $\ell\le5$. If $D\in\operatorname{Der}_{-k}(A)$ and the classes $Dx_i$ with $w_i=W$ span a space of dimension at most one over $K$ in some homogeneous coordinate system, then $D=0$.

**Theorem 4.** For $n\ge3$ and $k>0$, the inequality $e_3>W-k$ implies $\operatorname{Der}_{-k}(A)=0$. In particular $e_3\ge W$ suffices for all negative degrees.

**Corollary 5.** The rational Serre spectral sequence of every orientable fibration with positively elliptic fiber $F$ collapses at $E_2$ if $\dim_{\mathbb Q}(\pi_{\mathrm{even}}(F)\otimes\mathbb Q)\le7$. In any rank use half the cohomological degrees of the even generators and odd generator differentials in a pure minimal model. Collapse follows if $\ell\le4$ or if Theorems 3 and 4 together cover every homogeneous negative derivation. In particular $e_3\ge W$ suffices for $n\ge3$.

## Proof

A negative lift differentiates each equation into the ideal of earlier equations. Dividing every coefficient of its polynomial flow by the corresponding power of a common scale preserves motion on a component even when the undivided action vanishes on the reduced fiber. A presentation determinant supplies a missing equation on a block of variables. For five lower generators and at most one independent top image, simultaneous division at two parameters, a valuation bound and duality over a common quotient give a replacement of smaller degree. These arbitrary-rank arguments cover all presentations through six generators.

In rank seven two higher coordinates can move independently. The proof divides the polynomial additive action on the base while retaining only the velocities of the last one or two variables. In large positive characteristic a graded integral extension makes the parameters regular. A determinant pairing over the enlarged fixed ring allows correction of the tail velocities before division. The characteristic bound uses only the original list. Lifting a finite jet on a hypersurface factor transfers the resulting integrality statement to characteristic zero.

For the first pair $F,G$, integrality of the base velocities divided by $G$ on $F=0$ forces the pair into fixed coordinates. A second application to the pencil $G-\tau cF,F$ and the hypersurface conductor yields annihilating partial derivatives of $F$. A linear combination lowers the first degree. When $e_3\le w_6-k$ and $e_4>w_7-k$ in increasing weight order, the fourth equation may involve both last variables. The substitution $G=s^2$, $f_3=sv$ modulo $F$ gives an affine pair on the first five variables. A pole estimate and a finite replacement with perturbed later rows complete this case.

A possible remaining counterexample requires $n\ge8$, $\ell\ge5$ and $e_3\le W-k$. For $\ell=5$ it also requires at least two independent top images in every homogeneous coordinate system. The proof uses the grading and does not settle general local vanishing with three or more moving coordinates. In characteristic $p$, even $K[x]/(x^p)$ admits $Dx=1$.

## Reproducing the finite calculations

Run [the standalone verifier](verify_halperin_n7.py) from the repository root with Python 3.9 or later. It uses only the standard library and has no external data dependencies.

~~~sh
OMP_NUM_THREADS=1 python3 -W error -I -B verify_halperin_n7.py
OMP_NUM_THREADS=1 python3 -O -W error -I -B verify_halperin_n7.py
~~~

Each command runs both complete suites. Their outputs are identical and end in `PASS`. A failed check raises an exception even under `-O`.

The **294 named semantic negative controls** include algebraic counterexamples, altered identities and boundary inequalities. The arbitrary-rank suite has 204 controls and the seven-generator suite has 90 (NC-01 through NC-90). For example, NC-83 tests a strict inequality at equality. NC-76 checks the threshold $N=2c$ and computes a Newton step over $\mathbb Q$ with $c=2$. For $Q(Z)=Z^2+t^{2c}$ and $Z_0=t^c$, the values $Q(Z_0)=2t^{2c}$ and $Q'(Z_0)=2t^c$ have orders $2c$ and $c$. The step gives $Z_1=0$, where the derivative vanishes.

The calculations concern explicit systems, identities and finite arithmetic ranges. The manuscript proves the universal assertions algebraically.

### Arbitrary-rank suite

Each test computes the simultaneous kernel for one system, shift and field, reducing both source and target by the defining ideal. The table gives counts **per field** for $\mathbb Q$ and $\mathbb F_{101}$.

| Systems | Presentations | Matrices | Source columns |
|---|---:|---:|---:|
| Triangular, five variables | 24 | 100 | 400 |
| Triangular, six variables | 12 | 96 | 265 |
| Triangular, seven variables | 8 | 68 | 228 |
| Mixed systems, six and seven variables | 6 | 25 | 321 |
| Multiplicity-eight example, before and after replacement | 2 | 18 | 522 |
| **Total per field** | **52** | **307** | **1,736** |

Across both fields all **614 matrices** with **3,472 source columns** have zero kernel. The multiplicity-eight example has lengths 3,136 and 2,240. The two trial images transfer with shift $-2$ in 30 comparisons in weight 34, although the trial field fails a square relation. The positive controls recover the scalar kernel on $\mathbb F_p[x]/(x^p)$ for $p=2,3,5,7,13,101$ and kernel dimensions 4, 5 and 6 for the square-zero quotients in five, six and seven variables over both main fields.

#### Identities and bounded searches

- The calculations include 69 nonempty Jacobian minors, 748 top-coefficient comparisons, and arithmetic descent-grid iterations numbering 9,390 with $W-k<e<W$ and 18,390 with $e\ge W$ (including repeated rational representations, with 5,259 and 8,799 distinct reduced cases). The five-variable arithmetic grids cover 33,534 denominator-bound checks, 220,924 gcd-cancellation inequality checks and 213,082 short-interval inequality checks.
- The block tests include 4,092 exponent encodings and 714 strict-coupling exponent-inequality checks. The affine arithmetic grids cover 27,384 monic exponent cases, 143,586 weight profiles (including 2,160 auxiliary tuples with $e_1=T$ and 11,436 double ties), and 10,560 valuation caps.
- The examples include the doubly singular pair, the twisted cubic determinant $-656$, the three-cube obstruction with 21 low-degree monomials, the minimum $\lambda=1$ and the boundaries $e_2=W-k$ and $e_3=W-k$. Each of two common quotients gives 144 pairing entries and 36 module products. The specialized relative Koszul homology dimensions are $(2,4,2,0)$.
- The inverse search samples successive equations over $\mathbb Q$ and $\mathbb F_{101}$. For a stable prefix ideal $J\subseteq\mathfrak m^2$ it computes the kernel from $(R_d\cap\mathfrak m^2)/J_d$ to $R_{d-k}/J_{d-k}$, where $\mathfrak m=(x_1,\ldots,x_n)$ and $J_d=J\cap R_d$. Over $\mathbb F_{13}$ it enumerates projective choices for eight five-variable chain profiles with necessary axis tests. It visits 11,480 nodes, computes 3,583 restricted kernels and reaches no full list after pruning.

### Seven-generator and enlarged-base suite

| Family | Scope | Result |
|---|---|---|
| Seven-variable homogeneous square systems over $\mathbb Q$ | 18 systems, 113 shifts, 4,080 quotient source columns | Both rank computations give zero kernel at every shift. |
| Mixed local systems over $\mathbb Q$ | 54 systems, 1,350 candidate columns, four or five variables | The induced dimensions sum to 122 with final-ideal stability and zero with ordered identities. |
| Two tail variables over $K[r,b]/(r^a)$ | 15 systems, 840 candidate columns **per field**, $2\le a\le6$ | The corresponding sums are 100 and zero in each of $\mathbb Q$, $\mathbb F_{101}$, $\mathbb F_{1009}$ and $\mathbb F_{1000003}$. |

The two graded computations share the input polynomials. One reduces by a Gröbner basis, checks final critical pairs and verifies the Hilbert numerator. The other closes monomial blocks under the relevant equation multiples and uses Macaulay matrices with integer elimination. The 4,080 columns count the common quotient sources once. In the local tests the dimension of the induced space is the rank of the joint residue and constraint map minus the rank of the constraints alone.

- The suite checks 81 skew-pairing identities, 49 matrix entries, 378 coefficient tests, 112 defect chains and 11 predecessor steps in ordered prefixes.
- It tests 15 Frobenius differences and 100 free-basis cases, 112 scaled orbits, ten complete divisions with both tail corrections, six absorption powers and the module retraction over a polynomial line.
- It compares 171 trace monomials, checks leading Newton corrections at error orders 5, 6 and 7, and tests 40 lengths on a multiple fiber.
- The short-block grids cover 3,042 cost positions and 574 shortening inequalities. The degree grid has 16,926 cases with no tail, 5,124 with one tail, 148 with two tails and 1,280 in the exceptional three-row range. Separate negative controls test ties.

## Author contributions and use of AI

Qian Peng and Peiwei Wu conceived the research program, shaped the mathematical framework and proof strategy, and take responsibility for the content of the paper. An AI assistant (Antigravity) contributed to proof exploration, verification scripting, and manuscript drafting.
