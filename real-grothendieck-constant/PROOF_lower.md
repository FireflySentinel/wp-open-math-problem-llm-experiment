# Two lower bounds for the real Grothendieck constant in arbitrary dimension

Let \(S(M)\) be the maximum of the bilinear form of a real matrix \(M\) over two families of signs, and \(V(M)\) the supremum obtained when the signs are replaced by two families of unit vectors of an arbitrary real Hilbert space and the products by inner products. Here \(K_G^{\mathbb R}=\sup_{M\ne0}V(M)/S(M)\), over matrices of arbitrary size.

**Theorem.** The heat evolution of a four-region partition and the four-point moments of intersecting rotation planes give, respectively,
\[
 \begin{aligned}
 \text{heat evolution}\quad &\boxed{K_G^{\mathbb R}>\frac{10^{15}}{563936180230925}>1.77325029862512},\\
 \text{four-point moments}\quad &K_G^{\mathbb R}>\frac{10^{15}}{563937180486648}>1.77324715340998 .
 \end{aligned}
\]
Both lower bounds exceed the bound \(10^{14}/56394851756937\) of [Uyar, Theorem 1(i)](https://github.com/aliuyar1234/verified-math-bounds/blob/fdac19b5a0b88162229bec97a29f58040c76c9d6/145-real-grothendieck/PAPER.tex). The two proofs share the combined inequalities of Sections 5 to 7. Section 2 is used only for the first, and Section 3 only for the second. Both proofs take (4) as their one-variable input. The upper bound is proved separately in [PROOF.md](PROOF.md).

## 1　Two Gaussian operators

On the standard Gaussian space \(\gamma_n\) let \(\Pi_m\) be the orthogonal projection onto Hermite polynomials of total degree \(m\), and let \(\psi_j=\mathrm{He}_j/\sqrt{j!}\), in the probabilists' convention. For \(m=1,3,\ldots,21\) take
\[
10^9 q_m=(1000000000,-655465880,-158142384,48915490,86232165,76594207,
70949425,-6019394,-58133774,-38818227,15929423).
\]
and \(q_m=0\) otherwise. Let
\[
 \mathcal Q=\sum_m q_m\Pi_m+\beta\Pi_1-\alpha\Pi_3+\xi\Pi_7.
\]
The parameters are as follows.

| Proof | \(10^5\alpha\) | \(10^5\beta\) | \(10^5\xi\) | \(b\) |
|---|---:|---:|---:|---:|
| heat evolution | 75 | 90 | 20 | 0.563936180230925 |
| four-point moments | 50 | 61 | 0 | 0.563937180486648 |

We shall prove that there is \(b'<b\), independent of \(n\), such that all odd sign functions \(f,g\) satisfy
\[
 \mathcal E:=\langle f,\mathcal Q g\rangle\le(1+\beta)b'. \tag{1}
\]
Since only projections of odd degree occur and the form is bilinear, (1) also controls all functions with values in \([-1,1]\): first take odd parts, then write each bounded odd function \(u\) as an average of odd signs, for instance \(e\operatorname{sgn}(eu-r)\) over an independent uniform \(r\in[-1,1]\), with a fixed odd sign \(e\). Oddness is always understood almost everywhere.

To see that this gives the theorem, let \(T=\mathcal Q/(1+\beta)\). It is the identity on the space of degree one and has operator norm 1. The vector function \(L(X)=X/\sqrt n\) satisfies \(\langle L,TL\rangle=1\), and \(\widehat L(X)=X/\|X\|\) satisfies \(\|\widehat L-L\|_2^2\le\mathbb E(1-\|X\|^2/n)^2=2/n\). Approximate \(\widehat L\) by its conditional means on a finite measurable partition \((D_i)\), and let \(M_{ij}=\langle 1_{D_i},T1_{D_j}\rangle\). By (1), \(S(M)\le b'\). The conditional means lie in the unit ball; completing them to unit vectors with mutually orthogonal extra directions on the left and on the right leaves all inner products across the two sides unchanged. Refining the partition and then letting \(n\to\infty\), the vector value tends to 1, so \(K_G^{\mathbb R}\ge1/b'>1/b\).

Let \(h=(f+g)/2,\ k=(f-g)/2\). Then \((h,k)\) takes values in \(\{(\pm1,0),(0,\pm1)\}\), and \(\mathcal E\) is the sum of the multipliers times \(\|\Pi_m h\|^2-\|\Pi_m k\|^2\). Rotate coordinates and write \(X=(S,Y)\) so that \(\Pi_1 h=a S\), with \(a=\sigma x,\ \sigma=\sqrt{2/\pi},\ 0\le x\le1\); if the projection of degree one vanishes, the first axis may be chosen arbitrarily. Since \(|h|\le1\), \(a\le\mathbb E|S|=\sigma\). Write
\[
 A(Y)=\mathbb E_S Sh(S,Y),\quad U(Y)=\mathbb E_S k(S,Y),\qquad
 p(x)=\operatorname{erf}\sqrt{-\log x},\quad p(0)=1 .
\]
From now on a subscript \(r\) denotes the projection of degree \(r\) in \(Y\) alone. If there are no variables besides the first axis, all positive transverse degrees vanish. For every weight function with \(0\le b(S,Y)\le1\),
\[
 \mathbb E[|S|b]\le \sigma(1-x)\quad\Longrightarrow\quad \mathbb E b\le p(x).
\]
Indeed, choose \(l\) with \(\Pr(|S|\le l)=\mathbb E b\). Integrating \((|S|-l)(b-1_{\{|S|\le l\}})\ge0\) gives \(\sigma(1-e^{-l^2/2})\le\mathbb E[|S|b]\), so \(l\le\sqrt{-2\log x}\); the endpoints follow by taking limits. Moreover \(p'(x)=-\sigma/\sqrt{-2\log x}\) is decreasing, so \(p\) is concave.

The Gaussian correlation formula used below is \(\mathbb E[d(Y)d(Y')]=\sum_{r\ge0}\rho^r\|d_r\|_2^2\), where \(Y,Y'\) are jointly Gaussian, each standard, with cross-covariance \(\rho I\). The expectation of the product of the two Hermite generating functions with parameters \(v,w\) is \(\exp(\rho\langle v,w\rangle)\); comparing coefficients and approximating in \(L^2\) gives the formula.

## 2　Heat evolution constrains degrees three and six at once

Let \(B_s\), for \(0\le s\le1\), be a transverse standard Brownian motion independent of \(S\). Given its history up to time \(s\), the four terminal regions still form one partition with respect to the remaining Gaussian variables and \(S\). Set \(A_s^*=\mathbb E[A(B_1)\mid\mathcal F_s]\) and \(U_s^*=\mathbb E[U(B_1)\mid\mathcal F_s]\). Then
\[
 |U_s^*|\le p(|A_s^*|/\sigma).
\]
Indeed, let \(P=(S,B_1)\). Since \(|h(P)|+k(P)^2=1\), we have \(\mathbb E[|S|k(P)^2\mid\mathcal F_s]\le\sigma-|A_s^*|\). Applying the central-interval comparison of Section 1 conditionally to \(k(P)^2=|k(P)|\) gives the claim.

The function \(F(x)=p(|x|)^2\) is such that \(F(x)+\sigma^2x^2/3\) is concave on \([-1,1]\). For \(0<x<1,\ l=\sqrt{-2\log x}\) we have \(p'(x)=-\sigma/l\) and
\[
 F''(x)=-\frac{2\sigma}{l^3}\big[p(x)/x-\sigma l\big]\le-2\sigma^2/3,
 \qquad p(x)/x=\sigma\int_0^l e^{(l^2-u^2)/2}\,du\ge\sigma(l+l^3/3).
\]
At zero the derivative tends to zero from both sides. Hence, for any two times \(s\le t\),
\[
 \mathbb E[(U_t^*)^2\mid\mathcal F_s]
 +\tfrac13\mathbb E[(A_t^*-A_s^*)^2\mid\mathcal F_s]
 \le F(A_s^*/\sigma).
\]
Take \(s=0\) and branch at time \(t\) into two conditionally independent futures. The two endpoints have correlation \(t\), so Hermite orthogonality gives
\[
 \sum_{r\ge0} t^r\|U_r\|^2+\tfrac13\sum_{r>0} t^r\|A_r\|^2\le p(x)^2 .
\]
Taking \(t=1\) (or a monotone limit) gives the inequality used in this proof,
\[
 \|U_3\|^2+\tfrac13\|A_6\|^2\le p(x)^2. \tag{2}
\]
Here \(S A_6(Y)\) is an orthogonal component of \(h\) of total degree 7. This is what allows a positive \(\xi\) in the first set of parameters.

## 3　Four-point moments of intersecting planes

Let \(S,T\) be independent standard normal variables. Transversally, take a common anchor \(Z\) and independent directions \(W,W'\), all three independent standard Gaussian vectors, independent of \(S,T\). Let \(Y=\sqrt\rho Z+\sqrt{1-\rho}W,\ Y'=\sqrt\rho Z+\sqrt{1-\rho}W'\), \(0\le\rho\le1\). The two rotations act only on the transverse coordinates. Write \(P=(S,Y), P'=(T,Y')\). The same four signs can be paired in two ways:
\[
 k(P)k(P')\le k(P)^2k(P')^2
 =\tfrac14\big(1-f_P g_P-f_{P'}g_{P'}+(f_P f_{P'})(g_Pg_{P'})\big).
\]
The right-hand side is the indicator that the signs disagree at both points. After multiplication by \(e^{\min(S^2,T^2)/2}\), it is controlled on \(|T|\le|S|\) by \(k(P)^2\le1-\operatorname{sgn}(S)h(P)\). Since \(\mathbb E_T[e^{T^2/2}1_{\{|T|\le|S|\}}]=\sigma |S|\), the two halves together contribute at most \(2\sigma^2(1-x)\).

Set \(\mathcal U_v(Y)=\mathbb E_S[k(S,Y)1_{\{S^2/2\ge v\}}]\), and let \(\Pi_r^Y\) denote the transverse projections. Writing the exponential as \(1+\int_0^{\min(S^2,T^2)/2} e^v\,dv\), the weighted expectation of the left-hand side becomes
\[
 \sum_{r\ge0}\rho^r\left(\|\Pi_r^Y U\|^2+\int_0^\infty e^v\|\Pi_r^Y \mathcal U_v\|^2\,dv\right).
\]
The disagreement indicator above also bounds the absolute value of the product, so Fubini's theorem applies. The sums of squares at all truncation levels are nonnegative, so sum and integral may be interchanged. We take \(\rho=1\) and keep only transverse degree three. Project \(e^v\Pi_3^Y \mathcal U_v\) in \(L^2(e^{-v}dv)\) onto the span of \(1,v,\ldots,v^9\), whose Gram matrix is \(G_{jl}=(j+l)!\). The inner product with \(v^j\) is
\(\Pi_3^Y\mathbb E_S[k(S,Y)(S^2/2)^{j+1}/(j+1)]\).
Let \(V_{ji}\) be the coefficient of \((S^2/2)^{j+1}/(j+1)\) on \(\psi_{2i}\), \(0\le i\le10,\ 0\le j\le9\), and \(W_*=V^\top G^{-1}V\). Let \(\psi_\nu\) denote the product Hermite basis indexed by multi-indices. For each transverse multi-index \(\nu\) of degree three, write \(u_\nu=(\mathbb E[\psi_{2i}(S)\psi_\nu(Y)k(S,Y)])_{i=0}^{10}\). Then
\[
 \sum_{|\nu|=3}u_\nu^\top(E_{00}+W_*)u_\nu\le 2\sigma^2(1-x),\tag{3}
\]
where \(E_{jj}\) has 1 in the \(j\)-th diagonal entry and zeros elsewhere, indices starting from zero. \(W_*\) records the constraints on the same disagreement set at all truncation levels.

## 4　The one-variable input and the angular bound

We use the fibre form of [Heilman, Jones and Malavolta (HJM), Appendix B, (B.6) to (B.15)](https://arxiv.org/pdf/2610.10477v2#page=19). For the row index \(i\), counted from 0, take \(H_0,H_1,K_0,K_1,\ell_h,\ell_k,t_0\) and the two sets of angular weights from the [rational table](https://github.com/christophsjones/RealGrothendieck/blob/7ab01d11acbed7dbc729486f0db0294dae082d00/data/lower_rows.json), \(t_0\) being the field t. All these quantities are multiplied by \(s_i>0\). The six columns of RECORDS in [verify_lower.py](verify_lower.py) are, in order,
\[
 10^4 x_i,\quad 10^7 s_i,\quad 10^{12}e_1,\quad 10^{12}e_2,\quad
 10^{18}C_i/s_i,\quad \mathcal I_i .
\]
In addition \(e_0=e_3=5010/10^{12}\). The scalings and the four \(e_j\) are data from [Uyar, Section 1.1](https://github.com/aliuyar1234/verified-math-bounds/blob/fdac19b5a0b88162229bec97a29f58040c76c9d6/145-real-grothendieck/R2_REPORT.md); the \(e_j\) are not multiplied by \(s_i\).

Fix \(Y\), let \(h_p=(\mathbb E_S[\psi_{2j+p}(S)h(S,Y)])_{j=0}^{10}\), and define \(k_p\) likewise. The fibre inequality used is
\[
 \sum_{p=0}^1(h_p^\top H_p h_p+k_p^\top K_p k_p)
 +t_0(h_1)_0-2\ell_h^\top h_1-2\ell_k^\top k_1\le C_i. \tag{4}
\]
This step involves only two sign functions of \(S\). It does not require them to be odd on the fibre, and it places no row-dependent restriction on the range of \(x\).

**The cited integer bounds.** For row \(i\), take the integer quadratic polynomial \(P_i\) defined after HJM (B.19) from the .bin file named row followed by the row number in the [integer inputs](https://github.com/christophsjones/RealGrothendieck/tree/7ab01d11acbed7dbc729486f0db0294dae082d00/lower/inputs). The cited numerical lemma is \(P_i(\varepsilon)\le \mathcal I_i\) for all sign vectors \(\varepsilon\). Rows \(0,1,2,3,4,6\) use max_upper_integer or certified_upper_integer of proof in the [HJM certificates](https://github.com/christophsjones/RealGrothendieck/tree/7ab01d11acbed7dbc729486f0db0294dae082d00/lower/certificates). The other rows used take the refined integer bounds of [Uyar, Section 1.2](https://github.com/aliuyar1234/verified-math-bounds/blob/fdac19b5a0b88162229bec97a29f58040c76c9d6/145-real-grothendieck/R2_REPORT.md), namely bound for the corresponding row of lower.refinements in the [original program](https://github.com/aliuyar1234/verified-math-bounds/blob/fdac19b5a0b88162229bec97a29f58040c76c9d6/145-real-grothendieck/verify_r2.py), verified by finite_graph. This proof cites these integer bounds; what follows explains how (4) is checked from them.

**From the integer bounds to the continuous fibre.** First divide by \(s_i\). Write the left-hand side of (4) in terms of the first 22 Hermite moments of \(f,g\) as \(F(m)=m^\top Rm+\ell^\top m\), where \(R\succ0\). On each piece of length \(1/2\) in \([-9,9]\), use the equal subintervals specified by counts in the rational table. Following [HJM (B.16) to (B.20)](https://arxiv.org/pdf/2610.10477v2#page=21), let \(B_*\) be the quadratic Bernstein integration matrix of the two channels, \(\zeta=2Rm+\ell\), and \(\varepsilon=\operatorname{sgn}(B_*^\top\zeta)\). By convexity,
\[
 F(m)-F(B_*\varepsilon)\le \zeta^\top m-\|B_*^\top\zeta\|_1 .
\]
The right-hand side is controlled by the interpolation error of the Hermite polynomials of the two channels and by the exterior integral over \(|S|>9\). Let \(E_i\) be the whole upper bound of (B.18), and \(T_i\) the upper bound for its exterior term. The interior term uses the factor \(\sqrt{13/35}\) of Uyar, Section 1.2. Specifically, the kernel \(H(t)=u^2(3-4u)/24,\ u=\min(t,1-t)\) in the proof of (B.17) satisfies \(96^2\int_0^1 H^2=13/35\). On a subinterval \(I\) of length \(d\), applying the integral remainder with this kernel to a polynomial \(P\) and then Cauchy–Schwarz gives
\[
 \int_I|P-I_2P|\,d\gamma_1\le
 \frac{\sqrt{13/35}}{96}\,d^3 e^{d\max_I|S|}
 \sqrt{\gamma_1(I)\int_I |P'''|^2\,d\gamma_1}.
\]
The exponential factor bounds the ratio of the maximum to the minimum of the density. One more application of Cauchy–Schwarz over the subintervals of the same half-unit piece puts this factor in front of the interior sum of (B.18). Since the weights in both upper bounds are nonnegative, the interpolation and exterior errors total at most \(T_i+\sqrt{13/35}(E_i-T_i)\).

[verify_fibres.py](verify_fibres.py) recomputes (B.18) by integration by parts in 384-bit Arb, and obtains \(\Delta_i\) for the actual integer inputs from (B.19) and the sum of the absolute rounding errors of the coefficients. The diagonal sum over the two channels is rounded only once. Thus \(F(B_*\varepsilon)\le 2^{-44}P_i(\varepsilon)+\Delta_i\). The program checks, row by row,
\[
 2^{-44}\mathcal I_i+\Delta_i+T_i+\sqrt{13/35}(E_i-T_i)\le C_i/s_i ,
\]
so (4) holds.

**The angular bound.** For the angular weights \(w_j^{(N)}\) of each row, \(N=7,9,\ 1\le j\le (N-1)/2\), let
\[
 \Gamma_m=\sum_{N,j}w_j^{(N)}\cos^m(\pi j/N),\qquad B=B_7+B_9 .
\]
Take independent standard Gaussian vectors \(X,X'\). The values of an odd sign function at \(X\cos(\pi i/N)+X'\sin(\pi i/N)\) form an antiperiodic string \(\epsilon_{i+N}=-\epsilon_i\). Let \(B_N\) be any upper bound for \(\sum_{i,j}w_j^{(N)}\epsilon_i\epsilon_{i+j}/N\), \(0\le i<N\). Expanding the correlations by Hermite degree and averaging over \(f,g\) gives
\[
 \sum_{m\ {\rm odd}}\Gamma_m(\|\Pi_m h\|^2+\|\Pi_m k\|^2)\le B .
\]
Every row is checked to satisfy \(w_1^{(N)}\ge\sum_{j>1}\max(0,-w_j^{(N)})\), so \(\Gamma_m\ge0\).

Here \(B_N\) is obtained by direct counting on the circle. Set \(v_j=(-1)^{j+1}w_j^{(N)},\ s=\sum v_j,\ m_0=\min v_j\). In the periodic string \((-1)^i\epsilon_i\), take the \(k\) positions of the less frequent sign. If \(n_j\) of the unordered pairs among them are at cyclic distance \(j\), the objective is exactly \(-s+4(ks-\sum v_jn_j)/N\). For \(k=0,1,2\) the pair weight sum is bounded below by \(0,0,m_0\), respectively.

* \(N=7,\ v=(a,b,c),\ a\ge b\ge c\). If three points have two edges of distance 3, the remaining edge has length 1; otherwise at most one edge has length 3. Hence \(k=3\) uses \(\min(2c+a,c+2b)\).
* \(N=9,\ v=(a,b,c,d)\). Three points use \(3m_0\). If four points contain no adjacent pair, the cyclic gaps are \(2,2,2,3\) and the pair weight sum is \(3b+c+2d\). If exactly one pair is adjacent, at least one gap is 2, and some pair is at distance 4: otherwise the gaps in the cyclic order of step 4 are \(2,2,2,3\), which already gives three adjacent pairs in the original order. If at least two pairs are adjacent, use \(2a+4m_0\) directly. So \(k=4\) uses \(\min(3b+c+2d,a+b+d+3m_0,2a+4m_0)\).

It remains to take the maximum of the expressions over these \(k\).

## 5　Keeping the Hermite coefficients of one partition

Let \(r\) denote the transverse degree. Since \(h,k\) are odd, only the longitudinal parities \(p\in\{0,1\}\) with \(p+r\) odd occur. Start from \(L^h_p=H_p,\ L^k_p=K_p\), \(e^h_p=e_p,\ e^k_p=e_{2+p}\). For \(d=h,k\) define the symmetric matrix of order 11 \(M_r^d=L^d_p+e^d_p I\), and add the following to its \(j\)-th diagonal entry according to \(m=2j+p+r\le21\). Here \(i\) denotes the row index of the table.

| Channel | Added to the diagonal entry |
|---|---|
| \(h,\ m=1\) | 0 |
| \(h,\ m\ge3\) | \(\Gamma_m-q_m+\alpha 1_{\{r=0,m=3\}}-\xi 1_{\{m=7\}}\) |
| \(k,\ i<3\) | \(\Gamma_m+q_m\) |
| \(k,\ i\ge3\) | \(\Gamma_m+q_m-\alpha 1_{\{r<3,m=3\}}+\xi 1_{\{r=3,m=7\}}\) |

Nothing is added for \(m>21\), since the remaining coefficient there is \(-\Gamma_m\le0\). Row and column 0 are deleted from \(M_1^h\); the corresponding transverse coefficient of degree one vanishes by the choice of axis.

To check this table, first subtract the angular sum from \(\mathcal E\) and separate \((1+\beta-\Gamma_1)a^2\). Drop \(-\beta\|\Pi_1 k\|^2\) of the \(k\) channel, and the parts of the negative terms \(-\alpha\|\Pi_3 h\|^2\), \(-\xi\|\Pi_7 k\|^2\) not used in the table. The quadratic forms of \(L^d_p\) are controlled by the expectation of (4). Specifically, for \(d=h,k\) and each transverse multi-index \(\nu\), write
\[
 y_\nu^d=\big(\mathbb E[\psi_{2j+p}(S)\psi_\nu(Y)d(S,Y)]\big)_{j=0}^{10},\quad
 r=|\nu|,\quad p=1-(r\bmod 2).
\]
Expanding the expectation of (4) by transverse orthogonality, the quadratic terms give \((y_\nu^d)^\top L_p^d y_\nu^d\) for each \(\nu\), and the linear terms occur only for \(\nu=0\). Starting from the right-hand side \(B+C_i\) of the sum of the angular bound and (4), the part that must be added back, apart from the separated term of degree one, the linear terms and the terms of degree three treated separately below, is at most
\[
 \sum_{d,\nu}\left[e_p^d\|y_\nu^d\|^2-(y_\nu^d)^\top M_r^d y_\nu^d\right].
\]
where for \(r=1\) the zeroth coordinate of \(y_\nu^h\) is deleted accordingly. Terms of longitudinal degree above 21 are not in (4); after the angular sum is subtracted, their coefficients are all nonpositive.

Let \(u=(h(S,Y)-h(-S,Y))/2\). The squares of the four parity parts, weighted by \(e_0,e_1,e_2,e_3\), sum pointwise to at most
\[
 e_1+D(1-|u|),\qquad
 D=\max(0,\max_j e_j-e_1,\tfrac12\sum_j e_j-2e_1).
\]
This is because, when \(|u|=1,1/2,0\) respectively, only the second part is present, the four parts each carry \(1/4\), or the largest weight controls the sum. By \(\mathbb E S u=a\) and the central-interval comparison, \(\mathbb E(1-|u|)\le p(x)\). Bessel's inequality bounds the whole amount added back by \(e_1+Dp(x)\). For \(i<3\), use moreover \(\alpha\|\Pi_3k\|^2\le\alpha\mathbb E k^2\le\alpha p(x)\), increase \(D\) by \(\alpha\), and set \(\gamma=0\).

For \(i\ge3\) it remains to treat, for each transverse vector of degree three \(u_\nu=y_\nu^k\), the term
\(\alpha(u_\nu)_0^2-u_\nu^\top M_3^k u_\nu\). Set, for the two proofs,
\[
 J=\begin{cases}M_3^k&\text{heat evolution},\\
 M_3^k+(9\alpha/10)W_*&\text{four-point moments},\end{cases}
 \qquad \gamma=\alpha-\frac1{(J^{-1})_{00}}.
\]
For \(i\ge3\) the numerical part checks \(J\succ0,\ \gamma>0\), and for the four-point moments also \(\gamma\ge9\alpha/10\). From \(u^\top J u\ge u_0^2/(J^{-1})_{00}\) we get the following two estimates.

* The heat evolution uses (2); after summation the contribution is at most \(\gamma p(x)^2-(\gamma/3)\|A_6\|^2\). Increase \(M_6^h\) by \((\gamma/3)E_{00}\), since \(\|A_6\|^2\) is exactly the sum of squares of that coordinate.
* The four-point moments first give, for each \(u=u_\nu\), the upper bound \(\gamma u_0^2+(9\alpha/10)u^\top W_*u\). Since \(\gamma\ge9\alpha/10\) and \(W_*\succeq0\), summing and applying (3) gives \(2\gamma\sigma^2(1-x)\).

The other matrices with \(1\le r\le21\) are positive definite, as checked in Section 7. For \(r>21\) the original four matrices are positive definite and \(e_j\ge0\). This handles all positive transverse degrees.

For transverse degree 0 write
\[
 M_0^h=\begin{pmatrix}m&g^\top\\g&D_i\end{pmatrix},\quad
 \ell_h=(\ell_0,l),\quad R_i=D_i^{-1},\quad
 z=(\mathbb E\psi_{2j+1}(S)h)_{j=1}^{10},\quad z_i(x)=R_i(l-\sigma x g).
\]
\(D_i,M_0^k\) are positive definite. Completing the square in the mean block of \(k\) gives an upper bound; completing the square in the mean block of \(h\), the whole square is kept. Let \(\mathcal T_i F\) be the tangent line of a function \(F\) at the point \(x_i\) given in Section 7. By the concavity of \(p,p^2\),
\[
\begin{aligned}
 \mathcal E &\le Q_i(x)-(z-z_i(x))^\top D_i(z-z_i(x)), \\
 Q_i(x)&= C_i+B+e_1+\ell_k^\top (M_0^k)^{-1}\ell_k
 + (l-\sigma xg)^\top R_i(l-\sigma xg)\\
 &\quad +(2\ell_0-t_0)\sigma x+(1+\beta-\Gamma_1-m)\sigma^2x^2
 +D\,\mathcal T_i p(x)\\
 &\quad+\begin{cases}\gamma\,\mathcal T_i(p^2)(x)&\text{heat evolution},\\
 2\gamma\sigma^2(1-x)&\text{four-point moments}.\end{cases}
\end{aligned}\tag{5}
\]
(5) holds for every row on the whole of \([0,1]\). In all rows, \(z\) consists of the odd Hermite coefficients of one and the same function \(\mathbb E_Yh(S,Y)\); under Gaussian smoothing with correlation \(t\) along the first axis, the coordinates are multiplied by \(t^{2j+1}\) respectively. What follows uses this whole common set of coefficients.

## 6　The square loss between two rows

Write \(\|w\|_D^2=w^\top D w\). Setting the square in (5) to zero separately for each row would allow one partition to change \(z\) from row to row. Take two adjacent rows \(i,j\) and write \(x=(1-t)x_i+t x_j\), \(0\le t\le1\). For every column vector \(v\),
\[
\begin{split}
 &(1-t)\|z-z_i(x)\|_{D_i}^2+t\|z-z_j(x)\|_{D_j}^2\\
 &\quad\ge t(1-t)\big[2v^\top(z_i(x)-z_j(x))
 -v^\top(t R_i+(1-t)R_j)v\big].
\end{split}
\]
Indeed, the left-hand side minus the right-hand side is
\((1-t)\|z-z_i(x)+tR_i v\|_{D_i}^2+t\|z-z_j(x)-(1-t)R_j v\|_{D_j}^2\).
Take \(m_{ij}=(x_i+x_j)/2\) and
\[
 v=2(R_i+R_j)^{-1}(z_i(m_{ij})-z_j(m_{ij})).
\]
Then, on the whole interval,
\[
 \mathcal E\le (1-t)Q_i(x)+tQ_j(x)
 -t(1-t)[2v^\top(z_i(x)-z_j(x))-v^\top(tR_i+(1-t)R_j)v]. \tag{6}
\]
The right-hand side is a polynomial of degree at most three. This choice requires solving only one linear system in ten dimensions.

## 7　Fixed arithmetic and conclusion

Rows are joined in the order of the following table. The remaining intervals at the two ends use \(Q_i\) of the first and of the last row, respectively.

| \(i\) | 0 | 1 | 2 | 3 | 4 | 6 | 9 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| \(10^4x_i\) | 1250 | 3750 | 6250 | 7750 | 8250 | 8575 | 8725 | 8875 |
| \(i\) | 15 | 19 | 20 | 23 | 26 | 30 | 32 | 34 |
| \(10^4x_i\) | 9025 | 9225 | 9275 | 9425 | 9575 | 9775 | 9875 | 9975 |

[verify_lower.py](verify_lower.py) recomputes everything in 320-bit Arb enclosure arithmetic and in rational numbers. The program takes (4) as a known one-variable lemma. It checks the angular weight condition row by row and computes an \(LDL^\top\) factorization of each matrix specified in Section 5; the lower endpoints of the intervals of all pivots are strictly positive. \(V\) is constructed with
\[
 S^n=\sum_{k=0}^{\lfloor n/2\rfloor}
 \frac{n!}{2^k k!\sqrt{(n-2k)!}}\,\psi_{n-2k}(S).
\]
The program checks that the quadratic coefficient of every \(Q_i\) is positive. Both endpoints of (6) are included. If its derivative divided by 3 is \(a t^2+b t+c\) and the discriminant is positive, the point \((-b-\sqrt{b^2-4ac})/(2a)\) is also included when it lies in \((0,1)\); the other root is a minimum. For both proofs the program checks that every \(a\) and every discriminant is strictly separated from zero. On the two end segments, convexity means that only the endpoints are needed.

| Proof | Strict upper envelope of all bounds divided by \(1+\beta\) |
|---|---:|
| heat evolution | 0.563936180230925 |
| four-point moments | 0.563937180486648 |

With python-flint installed, run `python3 -I -B verify_lower.py`. Adding `--heat` or `--four` after the script name checks one of the two proofs alone. `python3 -I -B verify_fibres.py` recomputes all numerical steps of Section 4 from the integer bounds to (4). By default both programs read only the data files of the specified HJM revision; the root directory of a local checkout of that revision can also be passed at the end of the command. The decimal upper bounds in the table are taken as exact rational numbers. All comparisons are made before any numbers are printed.

Since the envelopes above come from finitely many strict comparisons, a single \(b'<b\) as in (1) can be taken. The finite-matrix approximation of Section 1 then gives the two lower bounds claimed, in arbitrary dimension.
