# An upper bound for the real Grothendieck constant via a stopping rule on Gaussian projections

**Theorem.** For all positive integers $m,n$ and every real matrix $A=(a_{ij})_{m\times n}$, let
\[
S(A)=\max_{\varepsilon_i,\delta_j\in\{-1,1\}}\sum_{i,j}a_{ij}\varepsilon_i\delta_j,\qquad
V(A)=\sup_{\|u_i\|=\|v_j\|=1}\sum_{i,j}a_{ij}\langle u_i,v_j\rangle ,
\]
where the vectors range over an arbitrary real Hilbert space. Then
\[
V(A)\le \frac{\pi}{2\cdot0.8826341959}\,S(A),\qquad
\boxed{K_G^{\mathbb R}<1.77966856}.
\]

The key point is to use, as a multiplier, the probability that both inputs choose to continue in one round of sampling. The even coefficients of this multiplier distribute the linear correlation of the next round over several odd degrees, and these terms cancel negative coefficients of the original kernel. Section 5 also shows that the $W$ value of the new kernel strictly exceeds the actual $W$ value of the original kernel.

## 1　From sign-correlation kernels to a dimension-free upper bound

Given any two finite families of unit vectors, standard Gaussian vectors are taken only on the finite-dimensional real space they span and on finitely many of its tensor powers. If for every such pair of families one can generate signs $\varepsilon_i,\delta_j$ on one probability space with
\[
\frac{\pi}{2}\mathbb E[\varepsilon_i\delta_j]=F(\langle u_i,v_j\rangle),
\]
we call $F$ realizable. This normalization is used throughout. For a power series with absolutely summable real coefficients write $\|F\|_1=\sum_k|F_k|$, where $F_k=[t^k]F$. For an odd series write
\[
W(F)=F_1-\sum_{k\ge3}|F_k|.
\]
If $F$ is realizable and $W(F)>0$, then
\[
K_G^{\mathbb R}\le\frac{\pi}{2W(F)}. \tag{1}
\]

Indeed, let $t_{ij}=\langle u_i,v_j\rangle$. By the definition of the optimal sign value, $\sum a_{ij}F(t_{ij})\le(\pi/2)S(A)$. For each $k\ge1$, $t_{ij}^k=\langle u_i^{\otimes k},v_j^{\otimes k}\rangle$, so $|\sum a_{ij}t_{ij}^k|\le V(A)$. Substituting the series and taking the supremum over the vectors gives $W(F)V(A)\le(\pi/2)S(A)$. If $A\ne0$, the second moment of the bilinear form under independent uniform signs is $\sum a_{ij}^2>0$ and its distribution is symmetric, so $S(A)>0$. This proves (1).

## 2　The fixed kernel and the intervals used

Let $D$ be the $\Phi$ of [G. Du, Sections 2 and 5](https://github.com/math-optimization-problems/c10a-real-grothendieck-constant/blob/ed68015ea7e61bdfcbac35adeb7af9b971d92245/PROOF.md). To fix the object used, let
\[
B(x)=\ell x+\sum_{k=1}^{14}\beta_k\sin(k\omega x),\quad
U(s)=s+\sum_{k=1}^{10}\eta_k\sin(2ks),\quad
f(y,X)=\operatorname{sgn}\!\left(y-U\!\left(\sum_{i=1}^4 B(X_i)\right)\right).
\]
Here $\ell,\omega,\beta,\eta$ and the odd polynomial $P$ are, respectively, linear, frequency_step, sine_coefficients, the amplitudes of outer_profile, and P in the [rational parameter file](https://github.com/math-optimization-problems/c10a-real-grothendieck-constant/blob/ed68015ea7e61bdfcbac35adeb7af9b971d92245/upper-bound-exact/certificate/c10a_v2_physical.json). Take five mutually independent pairs of standard Gaussians, the first pair $Y,Y'$ with correlation $P(t)$ and the other four pairs $X_i,X'_i$ with correlation $-t$. Then
\[
D(t)=\frac{\pi}{2}\mathbb E[f(Y,X)f(Y',X')].
\]
Write $P(t)=\sum p_k t^k$; then $\sum|p_k|=1$. For the first pair of Gaussians, project one standard Gaussian vector onto the unit vectors $\bigoplus_k\sqrt{|p_k|}\,u^{\otimes k}$ on the left and $\bigoplus_k\operatorname{sgn}(p_k)\sqrt{|p_k|}\,v^{\otimes k}$ on the right. Each of the other four pairs uses one independent common projection, negated on the right. This realizes $D$ on any finite families of vectors, and every sign has mean zero. The orthonormal Hermite expansion gives $D=(\pi/2)\sum_{n,\alpha}\widehat f_{n,\alpha}^{\,2}P(t)^n(-t)^{|\alpha|}$, so $D$ is an odd series and $\|D\|_1\le\pi/2$.

The following are all the numerical inputs used. Let $g=882634026899790/10^{15}$. Then
\[
W(D)\ge g,\qquad 0.882668<D_1<0.882669,\qquad D_{2j+1}<-A_j\quad(1\le j\le6),\tag{2}
\]
where

| $2j+1$ | 3 | 5 | 7 | 9 | 11 | 13 |
|---|---:|---:|---:|---:|---:|---:|
| $10^{12}A_j$ | 114760 | 38780 | 14170 | 5030 | 31602000 | 720 |

The precise source of (2) is [Du's fixed certificate](https://github.com/math-optimization-problems/c10a-real-grothendieck-constant/tree/ed68015ea7e61bdfcbac35adeb7af9b971d92245/upper-bound-exact/certificate) together with two estimates from Sections 3 to 5 of Du. Let $[a_k,b_k]$ be the interval hull of the $k$-th entries of coefficients_hex in the two files eng1_p181 and eng2_p181, indexed from zero. Section 5 of Du shows that the projected approximate coefficients lie in these intervals and that the total coefficient error up to degree 1603 is at most $E=2/10^{15}$. Hence $a_k-E\le D_k\le b_k+E$, which gives the six bounds in the table and the bounds on $D_1$. In the sum, $E$ needs to be subtracted only once, giving
\[
a_1-\sum_{3\le k\le1603,\ k\ {\rm odd}}\max(|a_k|,|b_k|)-E
\ \ge\ 882635364499790/10^{15}.
\]
The panelwise derivative bounds of Theorem 7 in Section 4 of Du give $\sum k^8 |D_k|^2\le (847012311/1024)^2$. For every odd $k\ge1605$, convexity gives $2k^{-8}<\int_{k-1}^{k+1}s^{-8}\,ds$. Hence
\[
 \sum_{k>1603}|D_k|\le\frac{847012311}{1024}
 \left(\sum_{k\ge1605,\ k\ {\rm odd}} k^{-8}\right)^{1/2}
 <\frac{847012311}{1024\sqrt{14\cdot1604^7}}<\frac{13376}{10^{10}} .
\]
Subtracting this term from the preceding lower bound gives (2).

## 3　The continuation rule

Let $\Phi_0$ be the standard normal distribution function, and take
\[
p=\frac{834}{10^9},\qquad r=\frac{9}{10},\qquad
a(x)=2\Phi_0(3x)-1,\qquad d(x)=1-|a(x)|.
\]
For the complete families of vectors, the random quantities of all rounds are generated in advance, independently of one another. Each round uses one common coin and processes only the inputs that have not yet produced an output.

1. With probability $1-p$, produce signs for all remaining inputs with a fresh realization of $D$, and stop.
2. With probability $p$, take a fresh common standard Gaussian vector. For each remaining unit vector, let $X$ be its projection. That input outputs $\operatorname{sgn}(X)$ with probability $|a(X)|$, and otherwise continues to the next round. Given the projections, the inputs make this choice independently, including when a left and a right vector coincide.

All future coins, projections and the random numbers used for the local choices are independent of the past. The first outcome of each round ends the whole process, so the process stops after finitely many rounds almost surely. Every output has mean zero, by the symmetry of the projection under sign change and the zero mean of $D$.

For any left and right inputs with inner product $t$, let $R(t)$ be $\pi/2$ times the expected product of their outputs. In the second outcome, let $X,Y$ be the two projections. If exactly one input continues, the expected product of the other input's output and the zero-mean future output of the continuing input is zero. If both continue, the same rule is applied afresh. Therefore
\[
 R=(1-p)D+p(L+CR),\qquad
 L(t)=\frac{\pi}{2}\mathbb E[a(X)a(Y)],\qquad
 C(t)=\mathbb E[d(X)d(Y)]. \tag{3}
\]
Here $C$ is a probability and carries no factor $\pi/2$. Write $a(X)$ as the conditional expectation of $\operatorname{sgn}(3X+Z)$ given $X$, with $Z$ an independent standard Gaussian. With independent copies of $Z$ on the two sides, the two noisy projections have correlation $rt$. A pair of standard Gaussians with correlation $s$ has opposite signs with probability $\arccos(s)/\pi$, by rotational symmetry in the plane. Hence
\[
 L(t)=\arcsin(rt),\qquad \mathbb E|a(X)|=\frac{2}{\pi}\arcsin\sqrt r=1-\frac{2}{\pi}\arctan\frac13.
\]
Let $c=C(1)$ and $b=\mathbb E d(X)=\frac{2}{\pi}\arctan(1/3)$. Since $d=1-|a|$,
\[
 C_0=b^2,\qquad c=\frac{2}{\pi}\arcsin r+2b-1. \tag{4}
\]
$L$ is an odd series with nonnegative coefficients. $C$ is an even series with nonnegative coefficients, because for the probabilists' Hermite polynomials $\mathrm{He}_k$
\[
 C_{2j}=\frac{\big(\mathbb E[d(X)\mathrm{He}_{2j}(X)]\big)^2}{(2j)!}.
\]
This follows from $\mathbb E[\mathrm{He}_k(X)\mathrm{He}_l(Y)]=\mathbf 1_{k=l} k! t^k$ and the $L^2$ expansion. Hence $\|C\|_1=c<1$. By (3), $R=((1-p)D+pL)\sum_{n\ge0}p^n C^n$ is an absolutely summable odd series.

## 4　Even moments of the continuation probability

Let $x=R_1$. By (2) to (4),
\[
 x=\frac{(1-p)D_1+pr}{1-pC_0},\qquad 0.88266<x<0.88267.
\]
Let $\varphi$ be the standard normal density. The function $d$ is absolutely continuous, with $d'(z)=-6\operatorname{sgn}(z)\varphi(3z)$ almost everywhere. Integrating by parts with $(\varphi\,\mathrm{He}_{n-1})'=-\varphi\,\mathrm{He}_n$ gives
\[
 \mathbb E[d(X)\mathrm{He}_{2j}(X)]
 =-\frac{6}{\pi}\int_0^\infty \mathrm{He}_{2j-1}(z)e^{-5z^2}\,dz
 =-\frac{3}{5\pi}B_j.
\]
Here $B_j$ is the number obtained by replacing each term $z^{2k+1}$ of $\mathrm{He}_{2j-1}$ by $k!/5^k$, because $\int_0^\infty z^{2k+1}e^{-5z^2}\,dz=k!/(2\cdot5^{k+1})$. Hence
\[
 C_{2j}=\frac{9B_j^2}{25\pi^2(2j)!},\qquad
 L_{2j+1}=\frac{\binom{2j}{j}r^{2j+1}}{4^j(2j+1)}.
\]
Substituting gives $L_{2j+1}+x C_{2j}>h_j$. For $j=6$, $L_{13}>0.004$ alone suffices.

| $2j+1$ | 3 | 5 | 7 | 9 | 11 | 13 |
|---|---:|---:|---:|---:|---:|---:|
| $B_j$ | $1$ | $-2.8$ | $13.08$ | $-85.632$ | $721.5504$ | not used |
| $10^5 h_j$ | 13759 | 5480 | 2900 | 1762 | 1163 | 400 |

## 5　Cancellation and the upper bound

Let $T=R-xt$. Separating the linear term in (3) gives
\[
 T=(1-p)(D-D_1t)+p\big[L-rt+xt(C-C_0)\big]+pCT.
\]
All coefficients inside the brackets are nonnegative. In the six degrees $2j+1=3,5,7,9,11,13$ they have the opposite sign to the first term. Using $|v-w|=v+w-2\min(v,w)$ for nonnegative $v,w$, let
\[
 M=\sum_{j=1}^6\min\big((1-p)A_j,p h_j\big)
 =\frac{1831494310442}{10^{19}}.
\]
Applying $\|CT\|_1\le c\|T\|_1$ to the last term gives an estimate covering all degrees,
\[
 (1-pc)\|T\|_1\le (1-p)(D_1-W(D)) +p[L(1)-r+x(c-C_0)]-2M .
\]
Since $(1-pc)x=(1-p)D_1+pr-px(c-C_0)$, subtracting gives
\[
 (1-pc)W(R)\ge (1-p)W(D)
       +p[2r-L(1)-2x(c-C_0)]+2M. \tag{5}
\]
Take $c_-=0.1225329$ and $c_+=0.1225330$. By (4), $c_-<c<c_+$ and $0.0419564<C_0<0.0419565$. Also $L(1)<1.11977$. Let
\[
 J=p\left[1.8-1.11977-2(0.88267)(c_+-0.0419564)\right]+2M.
\]
Using $W(D)\le D_1<0.882669$, (5) first gives
\[
 (1-pc)(W(R)-W(D))>J-p(1-c_-)\cdot0.882669>\frac{169}{10^{9}}.
\]
Since $0<1-pc<1$, this gives $W(R)-W(D)>169/10^{9}$. Substituting the lower bound of (2) into (5) gives
\[
 W(R)>\frac{(1-p)g+J}{1-pc_-}>0.8826341959 .
\]
Together with (1), $K_G^{\mathbb R}\le\pi/(2W(R))<1.77966856$, which completes the proof.

**The contribution of continuation alone.** If the continuing inputs are instead given independent uniform signs, the kernel is $F=(1-p)D+pL$. The recursion gives $R=F+pxtC+pCT$. For $j=1,5$ we have $F_{2j+1}<0$; let
\[
 M'=\sum_{j\in\{1,5\}}\min\big((1-p)A_j-pL_{2j+1},\,p\cdot0.88266\, C_{2j}\big).
\]
Counting only the cancellation in these two degrees, and using $\|T\|_1=x-W(R)$, we get
\[
 W(R)-W(F)\ge 2M'+px(2C_0-c)-pc\|T\|_1>6/10^9.
\]
Hence, with the same first-round rule, continuation by itself strictly increases $W$.

## 6　Numerical checks

All decimal truncations above are used as rational numbers. The bounds $3.141592653589<\pi<3.141592653590$ follow from $\pi=16\arctan(1/5)-4\arctan(1/239)$ by taking 16 terms of each alternating series and the next term. $\arctan(1/3)$ is treated in the same way. For $L(1)$ the first 96 terms are taken, and the remainder is at most the first omitted term divided by $1-r^2$. This gives the two-sided bounds needed for (4).

[verify.py](verify.py) in this directory recomputes the numerical values in (2) and (5) in integer and rational arithmetic from these series, the two tables and the original intervals cited in Section 2. Run `python3 -I -B verify.py`; alternatively pass the certificate directory at the pinned revision as the first argument. The projection quadrature and the derivative intervals of the base kernel are given by [Du's analytic proof and original verification programs](https://github.com/math-optimization-problems/c10a-real-grothendieck-constant/tree/ed68015ea7e61bdfcbac35adeb7af9b971d92245/upper-bound-exact).

To check the derivative estimate of Section 2, each of the 2048 equal intervals of $[0,\pi/2]$ is bisected once. On each of the two subintervals the upper bound of Theorem 7 in Section 4 of Du is computed with 320-bit ball arithmetic and compared with the same upper bound of the parent interval. All 4096 comparisons pass, so the parent bounds still cover the whole arc. The mean square of the subinterval bounds is less than $824519^2$; the proof still uses $847012311/1024$ from the original certificate. With python-flint installed, `python3 -I -B verify_tail.py /path/to/upper-bound-exact` recomputes the projection error, the integral moments, the matrix envelopes and the panelwise comparison above.
