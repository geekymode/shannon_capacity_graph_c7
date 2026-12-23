# Upper bounds for the seven-cycle

**22 December 2026.** I found no substantiated asymptotic upper bound below [Lovász’s bound](https://people.orie.cornell.edu/miketodd/cornellonly/or637/lovshannon.pdf). The [9a tracker](https://teorth.github.io/optimizationproblems/constants/9a.html) still lists it as the strongest upper bound. For $c=\cos(\pi/7)$,

$$
\Theta(C_7)=\sup_{n\ge1}\alpha(C_7^{\boxtimes n})^{1/n}
\le t=\frac{7c}{1+c}=3.317667207394095\ldots.
$$

## What changed in this study

The following arguments are proposals for independent review. They narrow the choice of semidefinite programs.

| Test | Result for the seven-cycle |
|---|---|
| [Pairwise Fourier positivity](#direct-calculation-1-pairwise-fourier-information) | Exact optimum $t^n$ at every block length. |
| [Consistent laws on small affine subspaces](slices.md) | Pair data attain $t^n$ at every multiple of four from eight on. Separate conditional first moments can also hold. |
| [One common triple table](slices.md#what-a-common-triple-table-changes-at-length-four) | At length four, a signed combination of 4,696 equations gives a strict improvement over $t^4$. |
| [The k-point SDP with rows indexed by vertices](hierarchy.md) | Its $n$th root tends to $t$ whenever $\log k=o(n)$, even with the extra size and conditioning tests described there. |
| [Rows indexed by pairs](fourth.md) | A fourth-moment inequality rejects one family that passes the preceding tests with $k=4$ for all $n\ge128$. The best possible rate at this level remains open here. |
| [Li’s Schatten family](#proposed-obstruction-for-lis-entire-schatten-family) | A block trace inequality gives an obstruction at every length and every finite $p\ge1$. |

The fourth-moment test isolates one two-by-two Gram matrix whose determinant must be nonnegative for a real code. At length 512 it rejects a table that passes the specified four-point program at a formal rate above 3.268. This is a relaxation value and gives no new code. The current proof exhibits one failed family. A better upper bound would require an exponential loss for **all** feasible families.

![Formal rates accepted by the four-point test approach the Lovász bound. A stronger test rejects the displayed family of moments.](relaxation.svg)

The curve plots $M^{1/n}$ for $M=\lfloor t^n/2048\rfloor$ from the [explicit separation](fourth.md#an-explicit-separation-from-length-128-onward). Rejecting these tables leaves open the possibility of other tables with the same sizes.

Run the exact checks with assertions enabled.

~~~sh
python3 check_blocks.py
python3 check_triples.py
python3 check_hierarchy.py
python3 check_fourth.py
~~~

## What the literature rules out

- [Bukh and Cox, Theorem 3 and Proposition 4](https://arxiv.org/pdf/1802.00476#page=2) give fractional Haemers value $7/2$ over every field, multiplicatively on strong powers.
- [Bi and Tang, Theorem 3](https://people.ece.cornell.edu/atang/pub/19/optimization_letters_2019.pdf#page=8) rule out improving theta with their conic program under three hypotheses. The cones must be copositive, contain their two-point matrix (8) at order two and satisfy their product property. Other semidefinite hierarchies remain possible.
- [O’Neill and coauthors](https://charlesponeill.com/maths-releases/seven-cycle-five/) report $\alpha_4\le112$ and $\alpha_5\le392$ for lengths four and five. Their finite computation was not rerun here. A bound at one length alone cannot bound the supremum above.
- [Mghirbi and Douglas, Proposition 3.3](https://arxiv.org/pdf/2610.20775#page=11) give a family of Rényi graph parameters. It starts at theta and is nondecreasing in the order through two, so none gives a smaller value.
- [Li’s December preprint](https://arxiv.org/abs/2612.15316) establishes a trace-norm improvement over theta for the McLaughlin graph and certain generalized quadrangles. It leaves $C_7$ open.

## Direct calculation 1. Pairwise Fourier information

Use the unnormalized Fourier transform on $\mathbb Z_7^n$. A nonempty code $S$ has difference distribution $f(x)=|S\cap(S+x)|/|S|$. Its sum is $|S|$, $f(0)=1$, $f,\widehat f\ge0$, and $f$ vanishes on $\{0,\pm1\}^n\setminus\{0\}$. The relaxation keeping precisely these conditions has optimum $t^n$ at **every** length.

Set $q(x)=(c+\cos(6\pi x/7))/(1+c)$. This is nonnegative, equals one at zero and vanishes at $\pm1$. Its Fourier weights are $t$ at zero, $t/(2c)$ at $\pm3$, and zero elsewhere. Thus $q^{\otimes n}$ is feasible with sum $t^n$.

For the reverse inequality take $K(0)=1$, $K(\pm1)=1/(2c)$ and $K=0$ elsewhere. Then $\widehat K(j)=1+\cos(2\pi j/7)/c\ge0$. Parseval gives

$$
1=\langle f,K^{\otimes n}\rangle\ge 7^{-n}\widehat f(0)(7/t)^n.
$$

Mode-resolved scores can guide construction even though these pairwise constraints alone cannot lower the upper bound.

## Direct calculation 2. Limits of separate slice inequalities

Fix all but $j$ coordinates. The restriction of $f$ to differences that are zero outside those coordinates averages the nonempty slices’ difference distributions, weighted by their sizes. Suppose we add every valid linear inequality on each such restricted distribution separately, for $1\le j\le k$. These constraints still admit

$$
f=(1-\lambda)\delta_0+\lambda q^{\otimes n},\qquad
\lambda=(t^k-1)^{-1}.
$$

Indeed, at width $j$ use the two-word code $\{0,x\}$ with weight $\lambda q^{\otimes j}(x)$ for every nonzero $x$ of positive weight. Each pair is legal. Its distribution is $\delta_0+(\delta_x+\delta_{-x})/2$. Evenness gives the required mixture, with remaining weight $1-\lambda(t^j-1)\ge0$ on a singleton. The full objective is $1+\lambda(t^n-1)$, whose $n$th root tends to $t$ for $k=o(n)$. This argument concerns separate pair distributions. It leaves joint consistency between slices and genuine higher moments open.

## Proposed obstruction for Li’s entire Schatten family

**Status.** The following is a direct argument for independent review. It is separate from the results in the cited papers. It would rule out one route to improving the upper bound. It gives no lower bound on the Shannon capacity.

Let $G=C_7^{\boxtimes n}$, $N=7^n$, $a=1+1/c$ and $b=a^n$. For $1\le p<\infty$, [Li’s equation (22)](https://arxiv.org/pdf/2612.15316#page=17) takes the infimum of

$$
\frac{\|S\|_p^p}{\min_i \|Q_i S Q_i\|_p^p}
$$

over finite-dimensional Hermitian $S$ and projections $Q_i=Q_i^*=Q_i^2$ with nonzero compressions and $Q_i S Q_j=0$ for distinct nonneighbors. Here $\|S\|_p^p=\operatorname{Tr}|S|^p$. I obtain

$$
\sum_i\|Q_i S Q_i\|_p^p\le b\|S\|_p^p,
\qquad O_p(G)\ge N/b=t^n.
$$

The projections need not be mutually orthogonal. The proof allows arbitrary ranks and imposes no symmetry on the matrices.

### 1. Fourier identity on the allowed blocks

Write $\Delta$ for deletion of off-diagonal blocks. For $h,i\in\mathbb Z_7^n$, let $U_h$ act on block $i$ by $\exp(2\pi\mathrm i\,h\cdot i/7)$. Set $\kappa_j=a$ except at $j=\pm3$, where $\kappa_j=a-7/(2c)$. Since $c>3/4$, $|\kappa_j|\le a$. The average of $\kappa_j\exp(2\pi\mathrm i\,jd/7)$ over $j$ is one for $d=0,\pm1$. Thus for any Hermitian block matrix $B$ supported on the diagonal and edges of $G$,

$$
B=\frac{1}{N}\sum_h\left(\prod_{\ell=1}^n\kappa_{h_\ell}\right)U_hBU_h^*,
\qquad \pm B\preceq b\,\Delta(|B|).
$$

The inequality follows from $\pm B\preceq|B|$ termwise and the uniform unitary average of $|B|$ being $\Delta(|B|)$.

### 2. A block trace inequality

Set $r=p/(p+1)$ and $F_r(A)=\operatorname{Tr}|A|^r$. For every Hermitian $A$ with the same block support, the claim is

$$
F_r(\Delta A)\le b^{1-r}F_r(A).
$$

Take $\varepsilon>0$. Choose a positive block diagonal $X$ satisfying

$$
X=\varepsilon I+\Delta(|B|),\qquad B=X^{-1/(2p)}A X^{-1/(2p)}.
$$

Such an $X$ exists by Brouwer’s fixed point theorem. The right-hand side is a continuous self-map of the compact convex interval from $\varepsilon I$ to $(\varepsilon+\varepsilon^{-1/p}\|A\|_\infty)I$ in the block diagonal Hermitian matrices. Here $\|\cdot\|_\infty$ is operator norm.

By step 1, $Y=X^{-1/2}B X^{-1/2}$ has operator norm at most $b$. Also $K=X^{-1/2}\Delta(B)X^{-1/2}$ is a contraction since $\pm\Delta(B)\preceq\Delta(|B|)\preceq X$. Hence

$$
A=X^{1/(2r)}Y X^{1/(2r)},\qquad
\Delta A=X^{1/(2r)}K X^{1/(2r)}.
$$

Use the singular-value facts below. The product bound gives $F_r(\Delta A)\le\sum_j s_j(X)s_j(K)^r\le\operatorname{Tr} X$. Interpolation between $Y$ and $A$ gives $\operatorname{Tr}|B|\le b^{1-r}F_r(A)$. Since $\operatorname{Tr} X=\varepsilon\dim(A)+\operatorname{Tr}|B|$, letting $\varepsilon$ decrease to zero proves the claim.

### 3. Apply the block inequality

Put $T_i=Q_i S Q_i$, $M=\sum_i\operatorname{Tr}|T_i|^p$ and concatenate the blocks $W_i=|T_i|^{p/2}$ into one horizontal matrix $W$. Then $A=W^* S W$ has the required support because $W_i=Q_i W_i$. Its $i$th diagonal block is $T_i|T_i|^p$, so $F_r(\Delta A)=M=\operatorname{Tr}W^*W$. The product bound and ordinary scalar Hölder give

$$
F_r(A)\le\sum_j s_j(W)^{2r}s_j(S)^r
\le M^r\left(\operatorname{Tr}|S|^p\right)^{1-r}.
$$

Step 2 now gives $M^{1-r}\le (b\operatorname{Tr}|S|^p)^{1-r}$. The smallest compression has $p$th power of its norm at most $M/N$, proving the displayed obstruction.

### Singular-value details

Write $s_j$ in decreasing order, padding by zeros. The product of the largest $k$ singular values is the operator norm of the $k$th exterior power, by singular value decomposition. Submultiplicativity bounds the partial products for a matrix product by the corresponding partial products of its factors. Such inequalities imply the corresponding sum inequalities for every positive exponent. Indeed, for decreasing sequences $u_j,v_j$ with $\prod_{j\le k}u_j\le\prod_{j\le k}v_j$ for every $k$, take logarithms and maximize the partial sums of $\log u_j-z$ over $k$, including $k=0$. This bounds $\sum_j(\log u_j-z)_+$ by the analogous sum for $v$. Integrate against $s^2 e^{sz}\,dz$ on $\mathbb R$ to obtain $\sum u_j^s\le\sum v_j^s$ for $s>0$. Zero entries contribute zero.

For interpolation apply the scalar three-lines theorem to unit-vector matrix elements of the $k$th exterior power of $X^{z/(2r)}Y X^{z/(2r)}$ on $0\le\Re z\le1$. Imaginary powers of $X$ are unitary. The boundary norms are bounded by $b^k$ and $\prod_{j\le k}s_j(A)$. At $z=r$ the matrix before taking exterior powers is $B$, giving

$$
\prod_{j\le k}s_j(B)\le b^{k(1-r)}\prod_{j\le k}s_j(A)^r.
$$

The sum inequality now gives the required trace estimate. For $p=1$ the same estimate follows directly. Then $B^2$ is similar to $YA$, so the spectral radius of each exterior power of $B^2$ is bounded by the corresponding operator norm for $YA$.

## Remaining directions

The [hierarchy calculation](hierarchy.md) explains why coupling triple probabilities alone cannot yield an exponential improvement in the stated SDP. The [fourth-moment calculation](fourth.md) identifies an additional constraint that can fail. The [Schatten sanity checks](check_upper.py) use only numerical examples. Independent review of the general argument is still needed.
