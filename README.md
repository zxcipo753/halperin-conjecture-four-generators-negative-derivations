# Divided flows and Halperin's conjecture for five generators

[Qian Peng](https://orcid.org/0009-0009-2486-2485) (corresponding author, [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au)) and [Peiwei Wu](https://orcid.org/0009-0008-3096-1669)

## Results

Let $K$ be a field of characteristic zero. Give $R=K[x_1,\ldots,x_n]$ positive integer weights $w_i$ and put $W=\max_i w_i$. Suppose $A=R/(f_1,\ldots,f_n)$ is finite-dimensional over $K$, where the equations are homogeneous of degrees $0<e_1\le\cdots\le e_n$. We allow repeated weights, repeated degrees and linear terms.

**Theorem 1.** If $1\le n\le5$, then $\operatorname{Der}_{<0}(A)=0$.

**Theorem 2.** For any $n\ge1$, the same vanishing holds if at most three variables have weight strictly below $W$.

**Theorem 3.** For any $n\ge2$ and positive integer $k$, if $e_2>W-k$ then $\operatorname{Der}_{-k}(A)=0$. In particular, $e_2\ge W$ implies vanishing in every negative degree.

**Corollary 4.** The rational Serre spectral sequence of every orientable fibration with positively elliptic fiber $F$ collapses at $E_2$ if $\dim_{\mathbb Q}(\pi_{\mathrm{even}}(F)\otimes\mathbb Q)\le5$. The two unrestricted-rank criteria also give collapse when applied to the even generators and relation degrees of a pure minimal model, using half the cohomological degrees.

The proof divides all coefficients of a polynomial flow by suitable fractional powers of successive parameters before passing to a reduced component. A filtration of fixed coefficient rings retains actions on nilpotents. In the remaining five-variable case a transverse parameter truncated at the multiplicity of each numerator prime preserves the divisibility needed for the degree contradiction. A determinant pairing handles the possible positive shift after clearing denominators.

The unrestricted conjecture remains outside these results. A nonzero action of degree $-k$ would require $n\ge6$, at least four variables below $W$, and $e_2\le W-k$. The equality example illustrates the loss of a parameter invariant during specialization. Its action on the final quotient is zero.

## Files

- [`main.tex`](main.tex) contains the proofs, the topological corollary, examples and bibliography.
- [`verify_halperin_n5.py`](verify_halperin_n5.py) contains the exact calculations and bounded searches.
- [`CITATION.cff`](CITATION.cff) gives the citation information.
- [`.zenodo.json`](.zenodo.json) contains the preprint metadata.

## Reproducing the finite calculations

Run both commands from the repository root with Python 3.9 or later. The verifier uses only the standard library and has no external inputs.

```sh
OMP_NUM_THREADS=1 python3 -W error -I -B verify_halperin_n5.py
OMP_NUM_THREADS=1 python3 -O -W error -I -B verify_halperin_n5.py
```

Both runs produce byte-identical standard output ending in `PASS`. Failures raise `RuntimeError` in either mode.

- The examples cover the five-variable leading syzygy, orbit cancellation, a ramified quadric, the branching root cover, a triple zero over a truncated parameter ring, and loss of the next invariant at equality. The script also checks the four-square lift, the square-zero quotient, and a characteristic-two example.
- The finite identities include 69 Jacobian minors, 288 cost products and 748 top-coefficient comparisons. The latter test the cancellation in the determinant proof. The alternating-pair calculation checks one concrete identity.
- The descent grid covers 9,390 cases with $W-k<e<W$ and 18,390 with $e\ge W$. The other grids test 33,534 denominator bounds, 220,924 gcd estimates and 213,082 short-interval estimates.
- Direct quotient Jacobian calculations give zero kernel for 392 matrices from triangular monic systems in five and six variables over $\mathbb Q$ and $\mathbb F_{101}$. This calculation allows linear terms.
- The inverse search fixes a derivation $D$ of degree $-k$ and a preceding stable ideal $J\subseteq\mathfrak m^2$, where $\mathfrak m=(x_1,\ldots,x_n)$. With $J_d=J\cap R_d$, `allowed()` computes representatives for

$$
\ker\left((R_d\cap\mathfrak m^2)/J_d \xrightarrow{D} R_{d-k}/J_{d-k}\right).
$$

The restriction omits ordinary linear monomials by the minimality argument in Section 2.3. In weights $(1,1,1,2,2)$ with $Dz=Dt=u$ and $x,y,u$ fixed, the unrestricted weight-two kernel for $J=0$ has dimension seven, including $z-t$. The restricted kernel has dimension six. Both dimensions are checked over $\mathbb Q$ and $\mathbb F_{101}$.

The inverse search samples successive equations over $\mathbb Q$ and $\mathbb F_{101}$. Over $\mathbb F_{13}$ it exhausts projective choices subject to necessary coordinate-axis tests for eight degree profiles of the chain $Dx_1=0$, $Dx_i=x_{i-1}$ for $2\le i\le5$, with consecutive weights starting at one or two. The enumeration visits 11,480 nodes and computes 3,583 restricted kernels. No branch reaches a complete list after pruning.

The proofs of Theorems 1–3 do not depend on any finite calculation or search.

## Author contributions and use of AI

Qian Peng and Peiwei Wu conceived the research program, shaped the mathematical framework and proof strategy, and take responsibility for the content of the paper. An AI assistant (Antigravity) contributed to proof exploration, verification scripting, and manuscript drafting.
