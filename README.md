# Polynomial orbits and Halperin's conjecture for four generators

[Qian Peng](https://orcid.org/0009-0009-2486-2485) (corresponding author, [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au)) and [Peiwei Wu](https://orcid.org/0009-0008-3096-1669)

## Results

Let $K$ be a field of characteristic zero and let $R=K[x_1,\ldots,x_n]$ have positive integer weights $w_i$. Suppose $f_1,\ldots,f_n$ are homogeneous of positive degrees and $A=R/(f_1,\ldots,f_n)$ is finite-dimensional over $K$. Linear terms are allowed.

**Theorem 1.** If $1\le n\le 4$, then $\operatorname{Der}_{-k}(A)=0$ for every integer $k>0$.

**Theorem 2.** For any $n\ge 1$, the same vanishing holds if at most two variables have weight strictly below $\max_i w_i$. The two smaller weights may differ. Neither theorem restricts the relation degrees beyond positivity.

Over $\mathbb Q$, doubling the grading and applying Meier's criterion gives collapse at $E_2$ of the rational Serre spectral sequence of every orientable fibration with positively elliptic fiber $F$ satisfying $\dim_{\mathbb Q}(\pi_{\mathrm{even}}(F)\otimes\mathbb Q)\le 4$.

The proofs compare the degrees of the defining equations along polynomial orbits with bounds imposed by their weights. A regular prefix in weights $(1,1,1,2,2)$ shows why the loss of two powers of the orbit parameter need not persist through a third equation.

## Files

- [`main.tex`](main.tex) contains the manuscript, including the self-contained algebraic proofs and the topological corollary.
- [`verify_halperin_n4.py`](verify_halperin_n4.py) contains the standalone exact calculations and bounded searches.
- [`CITATION.cff`](CITATION.cff) gives the citation information.
- [`.zenodo.json`](.zenodo.json) gives the preprint deposit metadata.

## Reproducing the finite calculations

Run both commands from the repository root with Python 3.9 or later. Only the standard library is needed.

```sh
python3 -W error -I -B verify_halperin_n4.py
python3 -O -W error -I -B verify_halperin_n4.py
```

The script checks the examples, identities for Jacobian minors, finite tables of degree inequalities, and the five-variable prefix. It samples stable sequences over the rationals and the field of 101 elements and exhausts a restricted family of chains and degree profiles over the field of 13 elements. Each successful run ends with `PASS`. The proofs of the two theorems are independent of these calculations.

## Author contributions and use of AI

Qian Peng and Peiwei Wu conceived the research program, shaped the mathematical framework and proof strategy, and take responsibility for the content of the paper. An AI assistant (Antigravity) contributed to proof exploration, verification scripting, and manuscript drafting.
