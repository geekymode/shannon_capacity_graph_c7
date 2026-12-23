# Which local constraints can improve the upper bound?

This is a proposed obstruction for independent review. Its finite data are in [blocks.json](blocks.json). Run `python3 check_blocks.py` to check them using integers only.

## Claim and scope

Use $c=\cos(\pi/7)$, $t=7c/(1+c)$, $N=7^n$, $K(0)=1$, $K(\pm1)=1/(2c)$ and zero elsewhere. Put $K_n=K^{\otimes n}$ and $D_n=\{0,\pm1\}^n$. Convolution is unnormalized. The [pair relaxation](upper.md#direct-calculation-1-pairwise-fourier-information) asks for $f\ge0$ with $\widehat f\ge0$, $f(0)=1$, $f|_{D_n\setminus\{0\}}=0$. Its objective is $M=\sum f$.

**For every multiple of four $n\ge8$ there is a pair solution with $M=t^n$ that passes both tests below.**

1. On every affine subspace of dimension at most $\lfloor n/10\rfloor$, its one- and two-point probabilities come from a genuine random independent set. These local laws agree on overlaps. This includes all coordinate slices of those dimensions.
2. For every distinct pair $0,x$ with $f(x)>0$ there is a nonnegative function $P_x$ with
   $$P_x(0)=P_x(x)=1,\qquad K_n*P_x=\mathbf1,\qquad P_x(z)>0\ \Longrightarrow\ f(z)f(z-x)>0.$$
   Thus each pair separately admits the conditional first moments required at equality.

The two tests use the same pair data. They allow distinct extensions of those data. They do **not** demand a common table of triple probabilities. The first test alone can also use integer $M=\lfloor t^n\rfloor$. Neither result exhibits an actual code of that size. Since the $n$th roots reach or approach $t$ on an unbounded subsequence, these tests alone cannot give an asymptotic improvement by bounding every block length.

## Why the second test matters

At equality, Parseval forces $\widehat f(k)=0$ at all nonzero frequencies with $\widehat K_n(k)>0$. The constant term gives $K_n*f=\mathbf1$.

For a uniformly translated code $C$ of size $M$, set $p=M/N$ and $F_{xy}=\Pr(x,y\in C)/p=f(x-y)$. A genuine table $T_{xy}=\Pr(0,x,y\in C)/p$ satisfies $0\preceq T\preceq F$ by conditioning on membership of zero. It has $T_{x0}=T_{xx}=f(x)$ and vanishes if any of the three pair probabilities is zero. At equality every nonconstant Fourier character with $\widehat K_n(k)>0$ is in the kernel of $F$ and hence of $T$. It follows that convolving each row of $T$ with $K_n$ gives a constant. At zero it equals $T_{x0}$ by the support constraint. Thus $P_x(z)=T_{xz}/f(x)$ would have to pass test 2.

Three patterns of pair differences fail this test. Write a pattern using absolute cyclic distances and omit zeros. One can drop coordinates where the two words coincide by summing $P_x$ over those coordinates with weights equal to the product of the corresponding $K$ entries. The projected function still convolves to one. Its endpoint values are at least one, hence exactly one by nonnegativity. At every other position within the closed neighborhood of either endpoint it must vanish.

| Pattern | Contradiction with $K_n*P_x=\mathbf1$ |
|---|---|
| $2$ | At the midpoint the two endpoints contribute $1/c>1$. |
| $3$ | At $1$ only the endpoint $0$ can contribute, giving $1/(2c)<1$. |
| $1,3$ | Take endpoints $(0,0),(1,3)$. At $(0,1)$ only $(0,0)$ and $(-1,2)$ can contribute. The latter would need value $(2c)(2c-1)>1$. |

The usual product of the one-letter optimum $q(u)=(c+\cos(6\pi u/7))/(1+c)$ fails already on the first row.

## A length-four substitute

Call a nonzero difference admissible if it lies outside $D_n$ and avoids the three failed patterns above **as its entire nonzero pattern**. Equivalently its coordinates contain one of $12,22,23,33,113$ as a subpattern. The [checker](check_blocks.py) verifies a function $G$ on four letters with

- $G(0)=1$, and $0<G(z)<1/10$ on admissible differences,
- zero elsewhere, $\widehat G\ge0$ and $\sum G=t^4$.

The table uses absolute distances sorted in increasing order. Each entry is $(a+b r+d r^2)/L$, with $r=2c$, the listed integer coefficients and common denominator $L$. The relation $r^3=r^2+2r-1$ follows from the seventh roots of unity. The polynomial is strictly increasing for $r>3/2$ and brackets its root between $1.8019377358$ and $1.8019377359$. Interval signs use these rational endpoints. The checker tests all 2,401 positions and the 35 frequency orbits. Evenness removes sine terms. The four possible doubled cosines are $2,r^2-2,1+r-r^2,-r$.

To find such data, take an invariant variable for each allowed orbit. Force the nonconstant Fourier coefficients lacking a distance-three frequency to zero. Maximize a common positive slack for all other Fourier coefficients, all positive off-origin entries and their distances below $1/10$. Choose rational values for free variables near the numerical solution and solve the equality system in $\mathbb Q(r)$. The checker only needs the saved values.

## Combining blocks

Write $n=4m$, $\delta=(t/7)^4<1/16$. Choose a uniformly random ordering of the coordinates and consecutive blocks of four. For this ordering set $H_m(0)=1$. For $z\ne0$ let $i$ be the first nonzero block, numbered from one. Set

$$H_m(z)=G(z_i)\delta^{m-i},\qquad f_n=\mathbb E H_m.$$

The Fourier transform of $H_m$ at a frequency with nonzero tail equals the transform of $H_{m-1}$ at that tail. With zero tail it equals $t^{4(m-1)}\widehat G$ at the first frequency block. This follows by splitting off the first block, using $H_{m-1}$ there if that block is zero and a constant on the tail otherwise. Induction gives nonnegative spectrum and mass $t^n$. A nonzero word has positive average exactly when it contains one of the five subpatterns, since that subpattern can be placed in the first block. Hence $f_n$ is feasible and $K_n*f_n=\mathbf1$.

## Test 1. A probability law on each small subspace

Every affine subspace $S$ of dimension $j$ projects injectively onto some $j$ coordinates $J$ by row reduction over $\mathbb F_7$. In fact the argument works for any set with this property. Fix $x\in S$. For each $y\ne x$ in $S$, the first block where the projected words differ can occur no earlier than the first actual difference. If the projected block is $i$ then $H_m(y-x)\le \delta^{m-i}/10$.

Let $L_i$ count positions of $J$ in block $i$ and let $U_i$ count them in later blocks. Injectivity bounds the number of projected words first differing at $i$ by $(7^{L_i}-1)7^{U_i}$. Put $\rho=j/n\le1/10$. When averaging over the ordering, expand each factor $7^{L}$ as a product of terms $1+6\,\mathbf1_{a\in J}$ for the positions concerned. In the block with the subtraction of one, the empty term disappears. Every remaining coefficient is nonnegative. The probability that $s$ prescribed positions belong to $J$ is at most $\rho^s$ by sampling without replacement. Thus with $B=(1+6\rho)^4$,

$$
\sum_{y\in S\setminus\{x\}} f_n(y-x)
\le \frac{B-1}{10}\sum_{h=0}^{m-1}(\delta B)^h
\le \frac{B-1}{10(1-\delta B)}<1,
$$

using $B\le(8/5)^4$ and $\delta<1/16$.

Assign mass $p f_n(y-x)$ to each unordered pair in $S$. Top each point's inclusion probability up to $p$ with singleton mass and put the rest on the empty set. This is possible since $p|S|\le (t/7)^n 7^{n/10}<1$. Only independent pairs get positive mass. Restrictions agree on intersections because laws with at most two points are determined by the inclusion probabilities of points and pairs. Globally the usual first moment matrix is positive semidefinite since $F$ has nonnegative spectrum and constant row sum $M$, so $F-p\mathbf1\mathbf1^\top\succeq0$.

For the first test with integer objective $M'=\lfloor t^n\rfloor$, mix $f_n$ with the unit mass at zero, keeping a fraction $(M'-1)/(t^n-1)$ of $f_n$ and use $p'=M'/N$. This only decreases the off-origin row sums.

## Test 2. Fix any allowed pair

The checker verifies five nonnegative tables $P$ for the minimal subpatterns, with both endpoint values one and $K_j*P=\mathbf1$ on $j=2$ or $3$ coordinates. Here keys are the lexicographic minimum under swapping the endpoints by $z\mapsto x-z$ and permuting equal coordinates of $x$. Each convolution is checked after multiplying by $r^j$. The tables solve a finite linear system with nonnegative unknowns.

We can extend such a table to extra coordinates by replacing $P(z)$ with $P(z)W_z(w)$, where each $W_z$ is nonnegative and convolves with the tail kernel to one. The full convolution remains one, by first summing over $w$. To preserve the two endpoints choose tail functions attaining one at the required tail words. Translates of $q^{\otimes k}$ suffice because $K*q=\mathbf1$.

Given an admissible $x$, move one minimal subpattern to the front by signed permutations and extend its table to four coordinates as above. Write $x=(a,b)$ in these coordinates and the remaining $n-4$ coordinates. Extend again as follows.

- At the prefixes $0,a$, take $W_0(w)=f_{n-4}(w)$ and $W_a(w)=f_{n-4}(w-b)$. A nonzero supported difference within the matching tail is admissible. The difference from the other endpoint already contains the chosen subpattern.
- At any other positive prefix $z$, both $z$ and $z-a$ are outside $D_4$ by the endpoint constraints. Take $W_z(w)=q^{\otimes(n-4)}(w-u)$, where $u_1=u_2=1$, $u_3=b_3+1$, $u_4=b_4+1$, and other entries are zero. There are at least four tail coordinates. Since $q(\pm1)=0$, a supported tail differs from zero in at least two positions and from $b$ in at least two positions. Each full difference now has at least three nonzero coordinates and at least one distance of two or three, hence is admissible.

This proves test 2. The missing step for a stronger relaxation is to couple different pairs. In particular, $f_n(x)P_x(y)$ would have to be symmetric under interchanging $x,y$ and under changing the origin of the triple, with a single positive semidefinite table satisfying the complementary constraint. Separate feasibility does not imply this.

## What a common triple table changes at length four

**Finite result, subject to independent review.** At $n=4$ the following translation-invariant three-point SDP has optimum strictly less than $t^4$. It gives a way to distinguish the two relaxations. It does not establish a new numerical record for $\alpha(C_7^{\boxtimes4})$ or a bound below $t$ on $\Theta(C_7)$.

Add the following conditions to the pair relaxation, with $F_{xy}=f(x-y)$.

- A real symmetric $T$ satisfies $0\preceq T\preceq F$.
- $T_{x0}=T_{xx}=f(x)$ and $0\le T_{xy}\le \min(f(x),f(y),f(x-y))$.
- $T_{xy}=T_{-x,y-x}$, so the value depends on the unordered triple up to translation.

These are necessary by the random translation argument above. The feasible set is compact because $f$ and $T$ take values in $[0,1]$ and the constraints are closed. We can average over signed coordinate permutations without changing the objective. If the value were $t^4$, then $f$ would vanish on the three additional patterns in the table above. All triples containing a forbidden pair would have zero weight. Moreover, for all $x,z$,

$$
E_{xz}=\sum_{e\in D_4} r^{4-|\mathrm{supp}(e)|} T_{x,z+e} - r^4 T_{x0}=0.
$$

This is the row convolution identity multiplied by $r^4$. The [integer weights](triples.json) give a linear combination $\sum_{x,z}w_{xz}E_{xz}$ with **every remaining coefficient positive**. The coefficient of $T_{00}=1$ is $7562-19483r+8508r^2>80$. All other variables are nonnegative, a contradiction.

Run `python3 check_triples.py` after `python3 check_blocks.py`. The first digit of each four-digit $x$ is its first coordinate. Each entry gives the base-seven encoding of $z$ as a decimal integer, most significant digit first, followed by the signed weight. The [checker](check_triples.py) expands the 4,696 rows directly, discards forced zeros and verifies signs in the same cubic field. It groups variables by sorting the four coordinate triples of distances and taking the minimum over the six global permutations of their three sides. This identifies legitimate symmetries. In one coordinate, the three cyclic distances determine the ordered positions up to translation and reflection. Indeed $|a-b|_7$ and $|a+b|_7$ differ for nonzero $a,b$, since equality would give $2a=0$ or $2b=0$ modulo seven. A global permutation of the sides comes from a permutation of the three words.

For discovery, restrict $z$ to $\{0,\pm1,\pm2\}^4$ and discard duplicate equations. The numerical matrix $A$ had 4,698 rows and 2,811 columns. Projecting between the row space and the region with all coordinates at least one produced a strictly positive row-space vector. Solving $A^\top w$ for that vector and rounding scaled weights to integers left two zero weights. Only the exact check of the remaining rows is needed for the contradiction.

**Why this gives no rate improvement.** The [k-point construction](hierarchy.md) gives feasible common triple tables at an integer objective with $n$th root tending to $t$, including both matrix constraints above. The improvement at length four therefore cannot force an exponential loss in this relaxation. The [next test](fourth.md) uses rows indexed by pairs.
