# What the cosine can tell us about a lower bound

Write $c=\cos(\pi/7)$. The upper bound $7c/(1+c)$ belongs to the cubic field $\mathbb Q(c)$. Our [51-round construction](README.md) has an exact rate $r$ in the interval

$$
3.25885749276528 < r < 3.25885749276529.
$$

**There is no rational function of $c$ with rational coefficients equal to $r$.** The decimal on the left is a rational cutoff chosen for verification. The result concerns the root that determines the best rate of this particular construction. The right endpoint bounds only this root. The actual Shannon capacity could still equal [Lovász's bound](https://people.orie.cornell.edu/miketodd/cornellonly/or637/lovshannon.pdf).

## A restriction on all finite partial codes in this range

Suppose a finite partial code has $a_j$ words with $j$ fixed letters, with $j\ge 1$ and $a_j$ nonnegative integers. Its weight is $W(t)=\sum_{j=1}^m a_j t^{-j}$, with $a_m>0$. It decreases strictly for $t>0$. The unique positive solution to $W(r)=1$ satisfies

$$
r^m-a_1r^{m-1}-\cdots-a_m=0.
$$

We show that **if $13/4<r<10/3$, then $r\notin\mathbb Q(c)$**. This includes the ordinary block-code rate $M^{1/n}$ when that rate falls in the same interval.

1. The equation is monic with integral coefficients. Thus $r$ is an algebraic integer. Each conjugate $s$ satisfies the same equation and is nonzero. The triangle inequality gives $1\le W(|s|)$, hence $|s|\le r$. No other conjugate is positive because $W$ is strictly decreasing.
2. Put $u=2c$. The seventh-root identity gives $u^3-u^2-2u+1=0$. This cubic is irreducible by the rational root test. Its other two roots are $u^3-3u$ and $2-u^2$, so all embeddings of $\mathbb Q(c)$ have image in the same real field.
3. If $r$ belonged to this field, its degree would divide three. A rational algebraic integer would be an integer, which the interval excludes. The three roots of its minimal polynomial would therefore be $r,-x,-y$ with $0<x,y\le r$. Their Vandermonde product belongs to $\mathbb Q(c)$ and its square is the integer discriminant. An element with rational square has degree at most two. Its degree also divides three, so the product is rational. The discriminant must be a positive integer square.
4. Write the minimal polynomial as $p(t)=t^3+a t^2+b t+d$. The bounds below leave only $7\cdot 11\cdot 37=2{,}849$ cases.

| Coefficient | Formula | Possible integers |
|---|---|---|
| $a$ | $x+y-r$ | $-3$ through $3$ |
| $b$ | $(r-x)(r-y)-r^2$ | $-11$ through $-1$ |
| $d$ | $-rxy$ | $-37$ through $-1$ |

We need $p(13/4)<0<p(10/3)$. The discriminant equals

$$
\Delta=a^2b^2-4b^3-4a^3d-27d^2+18abd.
$$

Only 16 positive discriminants survive the endpoint tests. In increasing order they are

~~~text
117   176   1053  1229  1384  1593  1929  1944
2156  2228  2889  3568  3757  3892  4400  4765
~~~

None is a square. This proves the restriction. It does not exclude more general expressions involving radicals or a limit of increasingly large codes. No assumption about an optimum over all codes entered the calculation.

## How the interval was checked

The [integer check](cosine.py) tests the cubic conditions with cleared denominators. It also evaluates the 51-round weight at both endpoints. The calculation uses scale $S=10^{60}$. Every mass in the recurrence is a sum or product of nonnegative terms. The integer parity counts are exact.

For a lower enclosure use the original evaluator. For an upper enclosure run the same arithmetic in a separate function with scale $-S$ and reverse the final sign. For positive $S$ the identity $\lfloor-ab/S\rfloor=-\lceil ab/S\rceil$ makes each product round up in magnitude. The initial reciprocal rounds in the same direction. This also works for zero terms.

| Trial rate | Excess $W(t)-1$, approximately | Certified sign |
|---|---:|---|
| 3.25885749276528 | $+1.4111174\times10^{-12}$ | Positive even after rounding down |
| 3.25885749276529 | $-4.6248819\times10^{-13}$ | Negative even after rounding up |

The [log](cosine.log) has both integer enclosures. Reproduce them from this directory with `python3 cosine.py`, optionally followed by a pinned `iterated` directory. This auxiliary argument is separate from the Lean capacity theorem.

## Where the cosine helps

For an independent code $S$ with indicator $f$, let $A$ be the cycle adjacency matrix and $K=I+A/(2c)$. Every distinct pair in $S$ has a coordinate with zero kernel value. Consequently $f^\top K^{\otimes n} f=|S|$. Equal-size codes always tie on this score.

The multiplier at frequency $k$ is $\prod_j (1+\cos(2\pi k_j/7)/c)$. Any coordinate equal to $\pm3$ makes it zero. This includes the useful $3$ and $(1,3)$ orbits in the [seed study](../fourier/#which-information-helps). A mode given zero weight by the kernel can still carry information about extensions and partners.

The individual mode powers do have exact expressions in $c$. Let $h_j$ count ordered pairs $(x,y)\in S^2$ for which $k\cdot(x-y)=j$ modulo seven. Since $h_j=h_{7-j}$ for $1\le j\le 3$, pairing conjugate roots gives

$$
|F_S(k)|^2 =
(h_0-2h_1+h_2) + (h_2-h_3)u + (h_1-h_2)u^2.
$$

The [exact ranking check](../fourier/exact_modes.py) uses these three integers and a rational interval for $u$. It confirms every strict comparison in the 1,620 equal-swap tests of $P_{13}$. The [interactive chart](../fourier/atlas.html) shows each orbit's power and relative kernel weight.

Doubling $k$ replaces a seventh root $\zeta$ by $\zeta^2$. Since $u=-(\zeta^3+\zeta^{-3})$, this sends $u$ to $2-u^2$. Reducing powers with $u^3=u^2+2u-1$ gives

$$
a+bu+du^2 \longmapsto (a+2b+3d)+du-(b+d)u^2.
$$

This works for sums over signed permutations as well. In five dimensions the 55 nonconstant orbits split into 18 triples and one fixed orbit. Thus [19 exact representatives recover all 55 powers](../fourier/#recover-all-55-powers-from-19-representatives). Conjugate values can rank codes differently because the substitution does not preserve real order.
