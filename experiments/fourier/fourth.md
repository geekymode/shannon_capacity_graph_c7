# A fourth moment detects the gap between the two matrix tests

**Proposed result for independent review.** One family of formal moments accepted by the [four-point program with fixed vertices](hierarchy.md) fails the full degree-four moment test for every $n\ge128$. Here *degree four* means the second level of the Lasserre hierarchy. The rows include monomials $X_iX_j$, so $E[p^2]\ge0$ is required for every quadratic polynomial $p$. This test excludes a particular family. Other feasible moment tables could still approach the Lovász rate.

## The moments being tested

Use the four-sample construction in [the preceding proof](hierarchy.md#a-small-sample-with-exact-size-identities) with $k=4$ and the original unmodified kernel $L_{xy}=\prod_i \ell(x_i-y_i)$. Take $R=a^n$, $M=\lfloor N/(2048R)\rfloor$ and $\lambda=M/N$. For this fixed $k$ the proof works without the auxiliary polynomial. Every nonzero entry of $S=J-L$ lies between $1-1/\sqrt2$ and $1+1/\sqrt2$. A product of at most four nonzero entries is therefore bounded above and below by positive constants. The denominator 2048 replaces the factor $n k^2$ in the asymptotic proof. We verify the resulting constants below.

Define $\rho=\sum_{d\in\mathbb Z_7}\ell(d)^2$ and let $Y=\sum_{x\in V} L_{0x} X_x$. If the full moment matrix were positive semidefinite, two applications of Cauchy–Schwarz would give

$$
E[X_0Y]^2\le \lambda E[X_0Y^2],\qquad
E[X_0Y^2]^2\le\lambda E[Y^4],\qquad
E[Y^4]\ge E[X_0Y]^4/\lambda^3.
$$

Here $X_0^2=X_0$ and translation symmetry gives $E[X_0]=\lambda$. The first inequality tests rows $X_0,X_0Y$ and the second tests $X_0,Y^2$.

## Computing the two sides

Write $Z$ for the total weight of the ordered four-sample law. Successive summation using the uniform estimates for $w_H$ in the preceding proof gives $Z/N^4\to1$. Expand its six factors $S_{ij}=1-L_{ij}$ by picking an edge subset $F$ of the complete graph on labels $1,2,3,4$. Each term factors over the $n$ coordinates. For a single coordinate let $D_F(z)=\prod_{ij\in F}\ell(z_i-z_j)$ and define

$$
h_F=7^{-2}\sum_{z_2,z_3,z_4}\ell(z_2)D_F(0,z_2,z_3,z_4).
$$

Splitting off $x=0$ in $X_0Y$ and using the two-point marginal for all other $x$ gives

$$
E[X_0Y]=\lambda+\frac{(M)_2 N^2}{Z}\sum_F(-1)^{|F|}h_F^n.
$$

At $F=\{12\}$ one has $h_F=\rho>3$. All other terms have $|h_F|<3$. Since $\rho>a$, the dominant term is negative and $E[X_0Y]=-(1+o(1))\lambda^2\rho^n$. Consequently the required lower bound on the fourth moment has exponential rate

$$
\lim_{n\to\infty}\big(E[X_0Y]^4/\lambda^3\big)^{1/n}=\rho^4/a^5>6.
$$

For the other side, group the four positions of a term in $Y^4$ by equality of their vertices. Write $\pi$ for the resulting set partition, $b$ for its number of blocks and $m_1,\ldots,m_b$ for their sizes. Define

$$
d_{m,F}=7^{b-4}\sum_{z_1,z_2,z_3,z_4}
D_F(z)\prod_{j=1}^b\ell(z_j)^{m_j}.
$$

The summation in the **unexpanded** sample law can include coincident sample points because they have zero weight. The expansion then gives exactly

$$
E[Y^4]=\sum_\pi\frac{(M)_b N^{4-b}}{Z}
\sum_F(-1)^{|F|} d_{m,F}^{\,n}.
$$

The [integer checker](check_fourth.py) verifies $|d_{m,F}|<4a^b$ for all five multiplicity patterns and 64 subsets $F$. The coefficient of each inner sum has $n$th root approaching $a^{-b}$. There are only 15 set partitions. Thus $\limsup |E[Y^4]|^{1/n}\le4$, contradicting the required rate above six.

## An explicit separation from length 128 onward

The following bounds make the preceding comparison finite. At $n=512$ the formal size already satisfies $M^{1/512}>3.268$, above the current provisional lower threshold. This number belongs to a relaxation. It gives no new code. Write $R=a^n$. For $n\ge128$ the one-letter checks give $2<a<7/3$, $a/\sqrt7<4/5$, $\rho>4$ and $\rho/a>3/2$. Thus $M\ge10$, $\lambda\le10^{-6}$, $\lambda R\le1/2048$, and $\lambda\ge 1/(2049R)$. The rounding bound follows from $t^n>3^n>2048\cdot2049$. For the length-512 comparison use $a<211/100$ and $(700/211)^{512}>2049(3.268)^{512}$. The telescope estimate for lists of size at most four is $\|w_H-\mathbf1\|_2\le15R$. Hence their sums lie between $0.99N$ and $1.01N$. In particular $0.9N^4<Z<1.1N^4$.

**Acceptance with fixed vertices.** Use the notation of [the signed matrix test](hierarchy.md#the-matrix-test-with-both-presences-and-absences). A conditional probability for a single remaining sample point is at most $8/(0.99N)<9/N$. The sum of the nonempty inclusion-exclusion weights relative to $y_A$ is at most $(1+9\lambda)^4-1<1$ for event tests. For matrix tests there are at most two absent vertices and this sum is at most $19\lambda$.

For each exposed pair $H$, let $T_H=\sum_x w_H(x)v_x^2$, $U_C=\mathbb E_{H\mid C}(w_H^\top v)^2$. The per-pair normalizer $w_H^\top S w_H$ lies between $0.99^2 N^2$ and $1.01^2 N^2$. Also $w_H\le4$, so the operator term inside the diagonal estimate costs at most $4MR\le N/512$. With $m,m-1\ge M/2$, this gives

$$
\tfrac13\lambda\,\mathbb E_{H\mid C} T_H+\tfrac15\lambda^2 U_C
\le Q_C\le 2\lambda\,\mathbb E_{H\mid C} T_H+2\lambda^2 U_C.
$$

Always $T_H\le4V_0$. Given $A$, the probability that an extra point is confusable with a specified vertex is at most $18(3/7)^n<1/2$. Otherwise each extra factor is at least $1/4$. Hence $\mathbb E_{H\mid A} T_H\ge V_0/32$. Further, $|(w_H-w_A)^\top v|\le6R\sqrt{V_0}$ since $\max w_A\le4$ and $\|w_{H\setminus A}-\mathbf1\|_2\le3R$. Comparing one exposed pair over $C$ with one over $A$ gives $U_C\le2U_A+288R^2 V_0$. Therefore

$$
Q_A\ge\lambda V_0/96+\lambda^2U_A/5,\qquad
Q_C\le8\lambda V_0+4\lambda^2 U_A+576\lambda^2R^2 V_0.
$$

The inclusion-exclusion error is bounded by $19\lambda$ times the second right-hand side. It is at most $Q_A$ since $19(8\lambda+576(\lambda R)^2)<1/96$ and $76\lambda<1/5$. This proves acceptance, including all absences.

**Rejection with pair rows.** Since $63(3/4)^n<1/10$, the negative contribution in the mixed moment has magnitude at least $0.9\rho^n$ before its prefactor. That prefactor is at least $0.75\lambda^2$ and $\lambda\rho^n\ge(3/2)^n/2049>10$. Consequently $|E[X_0Y]|\ge\lambda^2\rho^n/2$. The required fourth moment is strictly above $6^n/(16\cdot2049^5)$, whereas its actual absolute value is at most $15\cdot64\cdot4^n/0.9<1100\cdot4^n$. The first bound exceeds the second at $n=128$ and their ratio increases thereafter.

The first Cauchy–Schwarz inequality already follows from acceptance with $U=X_0$ and $g=s+tY$ for arbitrary real $s,t$. Therefore the **second** test must fail. For this family and every $n\ge128$,

$$
\det\begin{pmatrix}
\lambda & E[X_0Y^2] \\
E[X_0Y^2] & E[Y^4]
\end{pmatrix} < 0.
$$

## How to use the test

Run `python3 check_fourth.py` in this directory. The arithmetic uses the [cubic field and rational isolating interval](slices.md#a-length-four-substitute). The test sums over $7^4$ single-coordinate assignments, so its cost is independent of the power $n$. These checks verify the constants in the argument. A proof of a smaller asymptotic upper bound would have to control **every** possible set of moments, including ones with different correlations.

Each Cauchy–Schwarz test uses a two-by-two Gram matrix obtained by taking linear combinations of the monomial rows and the same combinations of columns. These tests can be computed before building the full moment matrix. For a translation-invariant candidate one may translate the center or change the coefficients of $Y$ without changing the validity of the test.
