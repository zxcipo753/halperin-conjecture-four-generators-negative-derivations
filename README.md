# Divided flows and Halperin's conjecture for six generators

[Qian Peng](https://orcid.org/0009-0009-2486-2485) (corresponding author, [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au)) and [Peiwei Wu](https://orcid.org/0009-0008-3096-1669)

**3.1.0** · **2026-12-13** · [Repository](https://github.com/zxcipo753/halperin-conjecture-four-generators-negative-derivations) · [Manuscript source](main.tex) · [Citation](CITATION.cff) · [Preprint metadata](.zenodo.json)

## Results

Give $R=K[x_1,\ldots,x_n]$ positive integral weights $w_i$ over a field of characteristic zero. Let $W=\max_i w_i$ and $\ell=\#\{i:w_i<W\}$, counting generators with multiplicity. Suppose $A=R/(f_1,\ldots,f_n)$ is finite-dimensional, where the equations are homogeneous of degrees $0<e_1\le\cdots\le e_n$. Repeated weights, tied relation degrees and linear terms are allowed.

**Theorem 1.** If $n\le6$, then $\operatorname{Der}_{<0}(A)=0$.

**Theorem 2.** In any rank, $\ell\le4$ implies $\operatorname{Der}_{<0}(A)=0$.

**Theorem 3.** Suppose $\ell\le5$ and $D\in\operatorname{Der}_{-k}(A)$ with $k>0$. If the images $Dx_i$ for $w_i=W$ span a space of dimension at most one over $K$ in $A$ in some homogeneous coordinates, then $D=0$. Theorems 2 and 3 imply Theorem 1, since six generators with five lower weights have a unique maximum.

**Theorem 4.** In any rank $n\ge3$, if $e_3>W-k$ for $k>0$, then $\operatorname{Der}_{-k}(A)=0$. In particular $e_3\ge W$ suffices for all negative degrees. The proof first establishes the criterion $e_2>W-k$ for $n\ge2$.

**Corollary 5.** The rational Serre spectral sequence of every orientable fibration with positively elliptic fiber $F$ collapses at $E_2$ if $\dim_{\mathbb Q}(\pi_{\mathrm{even}}(F)\otimes\mathbb Q)\le6$. The arbitrary-rank criteria give collapse when they cover every negative shift and derivation in the pure minimal model, using half the cohomological degrees.

## Proof

A negative lift preserves the ordered equation ideals. Dividing all iterates of its polynomial flow before passing to a component retains a nonzero image even when the original action disappears on the reduced fiber. For the third-degree criterion a moving pencil converts integral dependence into annihilation by partial derivatives. For four lower generators a determinant supplies a missing equation on the lower block.

With five lower generators the proof uses $f_2=s^2$ and $f_3=sv$ modulo $f_1$. The resulting exponent bound forces the first two equations to be affine in the moving lower coordinates. With three fixed lower generators, a valuation estimate gives a fixed annihilator $J$ of weight less than $e_1$. The rank condition on the top images allows the multiplication pairing to extend this annihilation to every velocity. After taking roots of the fixed variables, $J$ is regular on the surface defined by $f_3,\ldots,f_n$. A suitable $G'=f_2+Mf_1$ over the same field keeps the replacement finite. Duality over a common quotient transfers the action and strictly decreases $\sum_i e_i$.

A remaining exception would require $n\ge7$, $\ell\ge5$ and $e_3\le W-k$. When $\ell=5$ it would also require at least two independent top images in every homogeneous coordinate system. With more lower generators the unique-maximum case remains open.

## Reproducing the finite calculations

Run [the standalone verifier](verify_halperin_n6.py) from the repository root with Python 3.9 or later. It uses only standard-library integer and rational arithmetic and takes no external inputs.

~~~sh
OMP_NUM_THREADS=1 python3 -W error -I -B verify_halperin_n6.py
OMP_NUM_THREADS=1 python3 -O -W error -I -B verify_halperin_n6.py
~~~

Both runs print the same output ending in `PASS`. The verifier names all **204 semantic negative controls** and raises `RuntimeError` on failure in either mode. These calculations test examples, identities and bounded ranges. All four theorems are proved algebraically.

### Quotient Jacobians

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

### Identities and bounded searches

- The calculations include 69 nonempty Jacobian minors, 748 top-coefficient comparisons, and arithmetic descent-grid iterations numbering 9,390 with $W-k<e<W$ and 18,390 with $e\ge W$ (including repeated rational representations; 5,259 and 8,799 distinct reduced cases). The five-variable arithmetic grids cover 33,534 denominator-bound checks, 220,924 gcd-cancellation inequality checks and 213,082 short-interval inequality checks.
- The block tests include 4,092 exponent encodings and 714 strict-coupling exponent-inequality checks. The affine arithmetic grids cover 27,384 monic exponent cases, 143,586 weight profiles (including 2,160 auxiliary tuples with $e_1=T$ and 11,436 double ties), and 10,560 valuation caps.
- The examples include the doubly singular pair, the twisted cubic determinant $-656$, the three-cube obstruction with 21 low-degree monomials, the minimum $\lambda=1$ and the boundaries $e_2=W-k$ and $e_3=W-k$. Each of two common quotients gives 144 pairing entries and 36 module products. The specialized relative Koszul homology dimensions are $(2,4,2,0)$.
- The inverse search samples successive equations over $\mathbb Q$ and $\mathbb F_{101}$. For a stable prefix ideal $J\subseteq\mathfrak m^2$ it computes the kernel from $(R_d\cap\mathfrak m^2)/J_d$ to $R_{d-k}/J_{d-k}$, where $\mathfrak m=(x_1,\ldots,x_n)$ and $J_d=J\cap R_d$. Over $\mathbb F_{13}$ it enumerates projective choices for eight five-variable chain profiles with necessary axis tests. It visits 11,480 nodes, computes 3,583 restricted kernels and reaches no full list after pruning.

## Author contributions and use of AI

Qian Peng and Peiwei Wu conceived the research program, shaped the mathematical framework and proof strategy, and take responsibility for the content of the paper. An AI assistant (Antigravity) contributed to proof exploration, verification scripting, and manuscript drafting.
