# How far can the k-point SDP go on powers of the seven-cycle?

**Proposed result for independent review, 22 December 2026.** A three-point test including presence and absence constraints gives a strict improvement over theta at [length four](slices.md#what-a-common-triple-table-changes-at-length-four). For the family defined below, the improvement disappears on taking roots, even when the number of fixed vertices grows. This gives a reason to study matrices whose rows include **pairs of vertices**.

Let $V=\mathbb Z_7^n$, $N=7^n$, $c=\cos(\pi/7)$, $a=1+1/c$ and $t=7/a$. The confusable differences, including zero, form $D=\{0,\pm1\}^n$. Consider program (4) of [de Laat, Caluza Machado, de Oliveira Filho and Vallentin](https://doi.org/10.1007/s10107-021-01638-x) on $C_7^{\boxtimes n}$. It uses nonnegative numbers $\nu_S$ for $1\le |S|\le k$, zero on sets containing an edge. The singleton values sum to one. For every $|A|\le k-2$, it requires the matrix $(\nu_{A\cup\{x,y\}})_{x,y\in V}$ to be positive semidefinite. Write $\Delta_k(n)$ for the maximum of $1+2\sum_{|S|=2}\nu_S$.

**Claim.** For every integer sequence $k=k(n)\ge2$ with $\log k=o(n)$,

$$
\lim_{n\to\infty}\Delta_k(n)^{1/n}=t.
$$

The construction below also satisfies integer size identities, nonnegativity of all local event probabilities through $k$ vertices and the same matrix tests after conditioning on both presences and absences. The result concerns these specific tests. It leaves open the full second level of Lasserre, where rows can be indexed by two vertices at once. It does not construct codes of rate $t$.

For the upper estimate, average over translations. Then $f(x)=N\nu_{\{0,x\}}$ is feasible in the [pair relaxation](upper.md#direct-calculation-1-pairwise-fourier-information) with mass equal to the objective. Thus $\Delta_k(n)\le t^n$.

## A short proof for the original program with sublinear k

For $d\in\mathbb Z_7$ let

$$
\ell(d)=a\,\mathbf1_{d=0}-\cos(6\pi d/7)/c.
$$

It equals one on $0,\pm1$ and has absolute value below $1/\sqrt2$ elsewhere. The latter follows from $c>0.90$ and $|\cos(6\pi d/7)|<0.63$ at the four remaining positions. The unnormalized Fourier coefficients are $a$ except at $\pm3$, where they equal $a-7/(2c)$, also bounded in absolute value by $a$.

Set $L_{xy}=\prod_i\ell(x_i-y_i)$ and $S=J-L$, where $J$ is the all-ones matrix. The operator norm of $L$ is $a^n$. Entries of $S$ lie in $[0,2]$ and vanish exactly on confusable pairs, including the diagonal. Put $r=2^{-k}a^{-n}$ and, for nonempty $A$, set

$$
\nu_A=N^{-1}r^{|A|-1}\prod_{\{x,y\}\subseteq A} S_{xy}.
$$

Products over pairs always use distinct vertices. To verify the matrix for an independent $A$, set $b_x=r\prod_{z\in A} S_{xz}$ off $A$ and let $B=\operatorname{diag}(b)$. Divide by $\nu_A$ when $A$ is nonempty. Rows in $A$ then represent a constant one. On the other vertices the block is $B+BSB$, with column $b$ against the constant. Its Schur complement is $B-BLB\succeq0$ since $\max b_x\|L\|\le1$. When $A$ is empty, use the same argument with an auxiliary constant row and divide the block by $Nr$. Sets containing edges give the zero matrix.

The objective is $1+r(N-a^n)$, since $L$ has row sum $a^n$. This proves the claim for $k=o(n)$ in the original program. To permit larger $k$ and exact size constraints we change both the kernel and the way the moments are obtained.

## Stronger tests and a nearly constant kernel

Use formal zero-one variables $X_x$, with products reduced by $X_x^2=X_x$. Write $X_A=\prod_{x\in A}X_x$. We construct a linear functional $E$ through degree $k$ with $E[1]=1$ and $E[X_A]=0$ on sets containing edges. For an integer $M$ it will satisfy

$$
E[X_A\sum_x X_x]=M E[X_A]\qquad (|A|<k).
$$

For disjoint $A,B$ write $U=X_A\prod_{b\in B}(1-X_b)$. We require $E[U]\ge0$ if $|A|+|B|\le k$, and $E[Ug^2]\ge0$ for every affine linear $g$ if $|A|+|B|\le k-2$. These conditions give consistent probability laws on every set of at most $k$ vertices by inclusion-exclusion. The numbers $\nu_A=E[X_A]/M$ for nonempty $A$ are feasible in the original program with objective $M$ by the size identities. At $k=3$ the two choices $U=X_0,1-X_0$ imply both matrix inequalities in the [three-point test](slices.md#what-a-common-triple-table-changes-at-length-four).

We will use a symmetric matrix $S=J-L$ satisfying

$$
S_{xy}=0\quad(x-y\in D),\qquad |S_{xy}-1|\le1/(4k)\quad(x-y\notin D),
\qquad \|L\|\le R=a^n\exp(o(n)).
$$

Here and below the norm of a matrix is its Euclidean operator norm. A polynomial of degree $d=\lceil2\log_2(4k)\rceil=o(n)$ supplies this kernel. Define

$$
p_j(m)=\sum_{i=0}^j(-1)^i\binom ji\binom mi,\qquad
P(m)=\frac{\sum_{j=0}^d 2^{-j-1}p_j(m)}{1-2^{-d-1}}.
$$

The generating function for $p_j(m)$ in $j$ is $(1-2z)^m/(1-z)^{m+1}$. Multiply two such functions in $z,w$ and sum over $m\ge0$ with weight $2^{-m}$. The geometric sum is $2/(1-2zw)$ near zero. Comparing coefficients gives $\sum_{m\ge0}2^{-m}p_i(m)p_j(m)=2^{j+1}\mathbf1_{i=j}$. Thus $P(0)=1$ and

$$
\sum_{m\ge1}2^{-m}P(m)^2=\frac1{2^{d+1}-1}\le\frac1{16k^2}.
$$

For $x,y$ let $m$ count coordinates outside $\{0,\pm1\}$ in $x-y$. Take $L_{xy}=P(m)\prod_i\ell(x_i-y_i)$. The preceding estimate and the bound $|\prod_i\ell(x_i-y_i)|\le2^{-m/2}$ give the claimed entries.

In the expansion of $P(m)$ in $\binom mi$, each coefficient has absolute value at most two because $\sum_{j\ge i}2^{-j-1}\binom ji=1$. Each term $\binom mi$ selects $i$ coordinates in which the one-letter kernel is set to zero on $0,\pm1$. This masked kernel has norm at most the sum of its four absolute entries in one row, hence at most $2a$. Taking norms of tensor products and adding yields

$$
R=2a^n\sum_{i=0}^d 2^i\binom ni=a^n\exp(o(n)).
$$

The last estimate uses $d=o(n)$ and $\binom ni\le(en/i)^i$ for $i>0$. In particular $kR=o(\sqrt N)$ since $a<\sqrt7$.

## A small sample with exact size identities

For any list $H$ of at most $k$ vertices put $w_H(x)=\prod_{h\in H}S_{xh}$. Each factor is zero or lies in $[1-1/(4k),1+1/(4k)]$, so $0\le w_H\le2$. Telescoping the product and using $\|L_{\cdot h}\|_2\le R$ gives

$$
\|w_H-\mathbf1\|_2\le2kR,\qquad \sum_x w_H(x)=N(1+o(1)).
$$

These estimates are uniform and allow repeated vertices in $H$. In particular every independent list shorter than $k$ can be extended for sufficiently large $n$.

Sample an ordered $k$-tuple $(Z_1,\ldots,Z_k)$ with probability proportional to $\prod_{i<j} S_{Z_i Z_j}$. It is exchangeable and supported on distinct independent vertices. Set

$$
M=\left\lfloor\frac{N}{n k^2 R}\right\rfloor,\qquad \lambda=M/N,\qquad
y_A=E[X_A]=(M)_{|A|}\Pr[Z_1=x_1,\ldots,Z_{|A|}=x_{|A|}]
$$

for any ordering of $A$, where $(M)_j=M(M-1)\cdots(M-j+1)$. Here $M^{1/n}\to t$ and $M/k\to\infty$. Summing over the next sample point gives $\sum_{x\notin A} y_{A\cup\{x\}}=(M-|A|)y_A$, as required. The sampled set has size $k$. The rescaling by $(M)_j$ produces formal moments, with no claim of a joint law on all $N$ vertices.

Given a fixed independent prefix $A$, the next-point distribution is a mixture of $w_H/\sum w_H$ over lists $H$ containing $A$ of length $k-1$. Indeed, expose all other coordinates of the sample first. Thus $y_{A\cup\{x\}}/y_A\le4\lambda$ for $x\notin A$, for large $n$. For disjoint $A,B$ as above,

$$
\sum_{\varnothing\ne D'\subseteq B}y_{A\cup D'}/y_A
\le (1+4\lambda)^k-1=O(k\lambda)=o(1).
$$

Inclusion-exclusion yields $E[U]\ge0$. If $A$ contains an edge, every term vanishes.

## The matrix test with both presences and absences

Suppose $A$ is independent and $|A|+|B|\le k-2$. On multiplying by $U$ we can set the variables in $A$ to one and those in $B$ to zero. We may also absorb a constant into the remaining linear coefficients because the free variables sum to $M-|A|$ in all the required moments. More precisely, the size identity holds after multiplication by any polynomial of degree at most $k-1$, including $U$ times a linear polynomial. We therefore take $g=\sum_x v_x X_x$ with $v=0$ on $A\cup B$.

For $D'\subseteq B$ with $C=A\cup D'$ independent, put $Q_C=E[X_Cg^2]/y_C$ and $m=M-|C|$. Given the prefix $C$, expose all but the next two vertices of the sample. The exposed list $H$ has size $k-2$ and contains $C$. With $w=w_H$, $W=\operatorname{diag}(w)$ and $Z=w^\top S w$, the remaining pair has probability matrix $WSW/Z$ and marginal $\pi_x=w_x(Sw)_x/Z$. Averaging over $H$ gives

$$
Q_C=\mathbb E_H\left[m\sum_x\pi_x v_x^2+
\frac{m(m-1)}Z\left((w^\top v)^2-(Wv)^\top L(Wv)\right)\right].
$$

The diagonal term counts one new point, the second term two distinct points. Uniformly $(Sw)_x=\sum_z w_{H\cup\{x\}}(z)=(1+o(1))N$ with list concatenation, and $Z=(1+o(1))N^2$. The absolute value of the term containing $L$ is bounded by $2R\,m(m-1)\sum_x w_x v_x^2/Z$. Its ratio to the diagonal term is $O(\lambda R)=o(1)$. Consequently $Q_C\ge0$, and it is bounded above and below by positive constant multiples of

$$
\lambda\mathbb E_H\sum_x w_x v_x^2+\lambda^2\mathbb E_H(w^\top v)^2 .
$$

For the signed test we need a uniform comparison with $Q_A$. Write $V_0=\sum_x w_A(x)v_x^2$ and $h=w_A^\top v$. For every $H$ above, $w\le2w_A$ and

$$
|w^\top v-h|^2
\le V_0\sum_x w_A(x)(w_{H\setminus A}(x)-1)^2
\le 8 k^2 R^2 V_0.
$$

For $C=A$ the mean of $w_H(x)$ is at least a constant times $w_A(x)$, uniformly in $x$. To see this, each extra exposed point has probability at most $4/N$ at any given vertex by the one-point mixture. The chance one of them is confusable with $x$ is at most $4k3^n/N=o(1)$. Otherwise the extra factors have product at least $(1-1/(4k))^k\ge3/4$. Hence $Q_A$ bounds $\lambda V_0$ and $\lambda^2\mathbb E_{H\mid A}(w_H^\top v)^2$ up to constant factors.

Using the last squared error estimate first for $C$, then for $A$ to control $h^2$, gives

$$
Q_C=O\big(Q_A+\lambda^2 k^2 R^2 V_0\big).
$$

By inclusion-exclusion, $|E[Ug^2]/y_A-Q_A|$ is at most a constant times $k\lambda(Q_A+\lambda^2 k^2 R^2 V_0)$. This is $o(1)Q_A$ since $k\lambda=o(1)$ and $k^3\lambda^2R^2\le1/(n^2 k)$. The argument also covers $Q_A=0$. This proves the matrix test and the claimed limiting rate.

## Independent checks

[check_hierarchy.py](check_hierarchy.py) checks polynomial identities and a small instance with integer arithmetic. It uses a rational kernel, $n=2$, $k=4$ and $M=6$. It checks the rescaling and all 30 matrix tests up to symmetry. The proof above is the basis for the asymptotic claim. The [fourth-moment test](fourth.md) explains why the same argument does not establish a barrier for the full degree-four moment matrix.
