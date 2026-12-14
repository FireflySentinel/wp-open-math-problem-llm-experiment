# An upper bound for the Erdős minimum overlap constant

## 1. Result

Let $M(n)$ be the minimum, over all partitions of $\{1,\ldots,2n\}$ into two $n$-element sets $A,B$, of $\max_{d\in\mathbb Z}\#\{(a,b)\in A\times B:a-b=d\}$. For the continuous constant of [constant 1b in Tao's table](https://teorth.github.io/optimizationproblems/constants/1b.html) and the discrete limit,

$$
C_{1b}=\lim_{n\to\infty}\frac{M(n)}n
\ \le\ V=\frac{13224609047328062227366477217684175}{34723485241451659765797694201659392}
\ <\ 0.380854886984126670 .
$$

The exact value of the [reflection construction posted by kantrarian](https://github.com/teorth/optimizationproblems/pull/754#issuecomment-7680689970) is

$$
U=\frac{2222623034839318505235049072092808241614781695655349779}{5835878994329680778512929856205440089797427200000000000}.
$$

Here $C_{1b}$ is the infimum of $\sup_t\int f(x)g(x+t)\,dx$ over all measurable $f,g:[-1,1]\to[0,1]$ with $f+g=1$ and $\int f=1$, extended by zero outside the interval. Cross-multiplying the fractions gives $V<0.380854886984126670<U$. Below we give the profile attaining $V$, the construction formulas, and the verification at every shift.

## 2. Directed overlaps and mirror pairing

Take $N=54784$, $m=N/2$, $D=2^{50}$. For an integer vector $X\in[0,D]^N$, divide $[-1,1]$ into $N$ cells of equal length from left to right, numbered from $i=0$, and let $f$ equal $X_i/D$ on cell $i$. Let $g=1-f$, with both functions zero outside the interval. The values at cell endpoints do not affect the integrals. Write

$$
S_X(k)=\sum_{0\le i,i+k<N} X_i(D-X_{i+k}),\qquad
R_X(k)=\sum_{0\le i,i+k<N} X_i X_{i+k}.
$$

In particular $S_X(\pm N)=0$. If $F_X(j)=\sum_{i<j}X_i$ (counting only $i\ge0$), then for $0\le k\le N$,

$$
S_X(k)=D F_X(N-k)-R_X(k),\qquad
S_X(-k)=D(F_X(N)-F_X(k))-R_X(k).
$$

Let $H$ be [E. N. Lee's v1.2.0 integer profile](https://doi.org/10.5281/zenodo.25143416), stored in this directory as `lee-v1.2.0.json`. For $i<m$, add $v_{i+1}-v_i$ to cell $i$ and subtract the same amount from cell $N-1-i$, where $v_0=0$. Call the resulting vector $X=H+\delta$. The total mass is preserved, and $F_\delta(k)=v_{\min(k,N-k)}$. Hence

$$
S_X(\pm k)=S_H(\pm k)+E_X(k)\ \pm Dv_{\min(k,N-k)},\qquad
E_X(k)=R_H(k)-R_X(k).
$$

This reduces the directional changes at the four shifts $k,-k,N-k,k-N$ to a single prefix quantity. If $H^{\rm e}_i=(H_i+H_{N-1-i})/2$, then the mixed term $\sum_i(H^{\rm e}_i\delta_{i+k}+\delta_iH^{\rm e}_{i+k})$ changes sign under $i\mapsto N-1-k-i$, and so cancels at every shift simultaneously. The same cancellation applies to differences between adjacent shifts. The remaining common change $E_X(k)$ can be recovered exactly from the two sides.

## 3. Constructing the integer heights

Write $S=S_H$. For a given common change $E$, define for $0\le k\le m$

$$
P_k(E)=\max\{S(k)+E(k),S(N-k)+E(N-k)\},
$$

$$
B_k(E)=\max\{S(-k)+E(k),S(k-N)+E(N-k)\}.
$$

For fixed $E$, the larger of the two directions is $\max(P_k+Dv_k,B_k-Dv_k)$. Ignoring the height constraints and allowing real $v_k$, equating the two terms gives $(P_k+B_k)/2$. The construction parameter is the midpoint between the maximum of this balanced value and the original peak, rounded down:

$$
J=\max_k(P_k(0)+B_k(0)),\qquad
T=\left\lfloor\frac{2\max_j S(j)+J}{4}\right\rfloor
=13224609047327588834249145634220429 .
$$

The height constraints are exactly $-a_i\le v_{i+1}-v_i\le b_i$, where

$$
a_i=\min(H_i,D-H_{N-1-i}),\qquad b_i=\min(D-H_i,H_{N-1-i}).
$$

The pairing operation $\mathcal L(E)$ is defined as follows. Start from $l_k=\lfloor(B_k(E)-T)/D\rfloor$ and $r_k=\lfloor(P_k(E)-T)/D\rfloor$. For $l$, first set $l_{i+1}\gets\max(l_{i+1},l_i-a_i)$ for $i=0,\ldots,m-1$, then $l_i\gets\max(l_i,l_{i+1}-b_i)$ for $i=m-1,\ldots,0$. Apply the same two passes to $r$ with $a$ and $b$ interchanged. Take

$$
v_k=\max(l_k,\min(0,-r_k)).
$$

For $l$, the edge $i\to i+1$ costs $a_i$ and the reverse edge costs $b_i$; for $r$ it is the other way round. The two passes amount to taking, at each target point, the maximum over all starting points of the initial value minus the directed edge costs along the interval to the target. Edge costs are nonnegative, so turning back never increases this value. Hence $l$ and $-r$ both satisfy the adjacent-difference constraints required by the heights. These constraints are closed under pointwise maximum and minimum, so $v$ satisfies them too. Both applications check $l_k\le-r_k$ and $l_0\le0\le-r_0$. The vector built from $H$ and $v$ as in Section 2 is $\mathcal L(E)$.

First let $Z=\mathcal L(0)$, then, with

$$
E_Z(k)=\tfrac12\big(S_Z(k)+S_Z(-k)-S(k)-S(-k)\big),
$$

construct $X=\mathcal L(E_Z)$. Both applications adjust $H$. The second uses the common change produced by the first to correct the split between the two directions. The actual peak is computed directly from the final $X$, so there is no need to assume $E_X=E_Z$, nor to treat the construction parameter $T$ as an upper bound. `construct.py` implements these formulas term by term. The final $X$ differs from $H$ in 240 cells.

## 4. Exact verification at every real shift

The `H` array of `witness.json` lists the final vector $X$. Integer arithmetic gives

$$
\min X_i=0,\qquad \max X_i=D,\qquad 2\sum_i X_i=ND=61681300496466313216 .
$$

So $f,g$ are admissible and $\int f=1$. Let $b=2^{120}$ and compute

$$
\left(\sum_{i=0}^{N-1}X_i b^{N-1-i}\right)
\left(\sum_{j=0}^{N-1}(D-X_j)b^j\right).
$$

The coefficient of exponent $N-1+k$ is exactly $S_X(k)$. Every coefficient is nonnegative and at most $ND^2<2^{116}<b$, so there are no carries. Reading from the low end, each term occupies 15 bytes. `verify.py` computes all $2N-1=109567$ terms from this product. `direct.cpp` independently sums $R_X(k)$ term by term for each nonnegative shift and obtains both directions from the prefix formula of Section 2. In the direct summation every product and every partial sum is at most $ND^2$, which fits in a signed 128-bit integer. The two programs give the same largest and second largest values.

| shift $k$ | $S_X(k)$ |
| ---: | ---: |
| $-15664$ | 13224609047328062227366477217684175 |
| $-15665$ | 13224609047328028604881824449996110 |

Let $C_f(t)=\int_{\mathbb R} f(x)g(x+t)\,dx$. For $t=2(k+\theta)/N$ with $-N\le k<N$ and $0\le\theta\le1$, each cell overlaps the two adjacent shifted cells in proportions $1-\theta$ and $\theta$, and the terms outside the interval vanish. Therefore

$$
C_f(t)=\frac{2}{ND^2}\big((1-\theta)S_X(k)+\theta S_X(k+1)\big).
$$

For $|t|\ge2$ the overlap is zero. So the unique maximiser is $t=-979/1712$, with maximum $2S_X(-15664)/(ND^2)=V$. This proves the continuous upper bound.

## 5. Discrete partitions and the limit

We now show directly that the same upper bound holds at every sufficiently large size. Take any admissible measurable profile $f$ and let $\mu(f)=\sup_t C_f(t)$. Divide $[-1,1]$ into $2n$ cells of length $1/n$, let $p_i$ be the average of $f$ on cell $i$, and let $f_n$ be the corresponding step function. Then $\sum p_i=n$ and $\|f_n-f\|_1\to0$. Indeed, taking cell averages does not increase the $L^1$ distance; for a step function with finitely many steps only the cells containing a jump contribute an error; and any bounded measurable function can first be split into layers by value, after which the measurable set of each layer is approximated in measure by a finite union of intervals. The latter approximation is obtained by truncating a countable cover by intervals whose total length is arbitrarily close to the measure of the set. Hence $\sup_t |C_{f_n}(t)-C_f(t)|\le 2\|f_n-f\|_1=o(1)$.

Put the $i$-th integer into $A$ independently with probability $p_i$, and the rest into $B$. For each $0<|k|<2n$, let $Y_k$ be the number of $(a,b)\in A\times B$ with $b-a=k$. Distinct endpoints are independent, so

$$
\mathbb E Y_k=\sum_{1\le i,i+k\le2n}p_i(1-p_{i+k})
=nC_{f_n}(k/n)\le n\mu(f)+o(n),
$$

with the error uniform in $k$. For fixed $k$, split the edges of difference $|k|$ into two groups by alternating positions along each arithmetic chain. Edges in the same group share no endpoint, so the corresponding indicators are independent.

For $r\le2n$ independent variables with mean zero and absolute value at most 1, the fourth moment of their sum is at most $r+6\binom r2\le12n^2$, since every term containing a factor that appears only once has expectation zero. For the centred edge count of each group, and for $|A|-n$, the probability of exceeding $n^{4/5}$ in absolute value is at most $12n^{-6/5}$. There are fewer than $8n+1$ such quantities, so for every sufficiently large $n$ all the constraints hold simultaneously. Changing the membership of at most $n^{4/5}$ integers balances the two sets, and each change affects at most two edges of a given shift. The zero shift has no cross pairs. Hence

$$
M(n)\le n\mu(f)+o(n)+4n^{4/5}.
$$

Since the two sign conventions for the difference are equivalent once the maximum is taken, letting $n\to\infty$ first and then taking the infimum over $f$ gives $\limsup M(n)/n\le C_{1b}$. Conversely, for any equipartition, the indicator function on the same grid satisfies the linear interpolation formula of Section 4, and its maximal overlap equals the largest multiplicity of a cross difference divided by $n$; hence $C_{1b}\le M(n)/n$ for every $n$. This proves everything stated in Section 1.

## 6. Checking

Run `python3 -I -B verify.py` in this directory to check the upper bound independently; it needs only `witness.json` and the Python standard library. `python3 -I -B construct.py` rebuilds the certificate from `lee-v1.2.0.json` and compares it entry by entry. The independent direct summation is `clang++ -O3 -std=c++17 direct.cpp -o direct && ./direct < witness.json`.
