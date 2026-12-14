# The growth constant of ternary cap sets exceeds 2.229710563

14 December 2026

## 1　Result and construction

Let $r(n)$ be the largest size of a set in $\mathbb F_3^n$ satisfying $u+v+w=0\Rightarrow u=v=w$. Such a set is called a cap. Direct products give $r(m+n)\ge r(m)r(n)$, so the constant $C_4$ of [Tao's table of constants, 4a](https://teorth.github.io/optimizationproblems/constants/4a.html) is $\lim_n r(n)^{1/n}=\sup_{n\ge1}r(n)^{1/n}$.

**Theorem.** $C_4>2229710563/10^9=2.229710563$. This exceeds the [lower bound $2.22969266$ of Wu v4](https://github.com/deletfsi/cap-set-growth-constant/blob/39a732e2b70092dc748e480d9ffdb79ef74fb9a7/versions/v4/FlagSolution.lean#L24-L35). The proof below starts from $C_4\ge2$.

Give $+1,-1,0$ the weights $1/2,1/2,x$ respectively; the weight of a word is the product of the weights of its coordinates. Let $F(x)$ be the limit as $n\to\infty$ of the $n$-th root of the largest total weight of a cap of length $n$. It exists, again by direct products, and $1\le F(x)\le 1+x$. Below we use

$$
\eta=\frac{10661655}{33554432},\qquad B=\frac{320731}{10^6}.
$$

The key step is to prove, for every integer $b\ge131$ and real $x>0$,

$$
 F(x)^b\ \ge\ \frac{C_4}{3}\,\eta bx\,F\!\left(\frac{B}{\eta bx}\right). \tag{1}
$$

Each block is allowed to contain exactly one zero or no zero at all. When the block sums agree, a line mixing the two kinds of words gives two edges of the Boolean lattice with a common endpoint. We read one binary value at each endpoint and take the XOR of the two values as the sign bit of the edge. The bit at the common endpoint cancels, and the other bit distinguishes the two edges. The difficulty is that the same endpoint can have two allowed directions of extension, so an endpoint does not determine the pivots of the other end. Section 3 gives a reading that works at both ends in spite of this branching. It lets the retention rate $\eta$ of words with one zero and the retention rate $B$ of words with no zero hold in the same construction. The change of parameter on the right-hand side of (1), applied twice, returns the original value, which allows the subsequent levels to be eliminated in one go.

## 2　Binary rows and words with one zero

Take infinitely many independent uniform rows in $\mathbb F_2^b$ and arrange them as a matrix $H$. Its columns are almost surely linearly independent; only this event is used below. For $S\subseteq[b]$, let $V_S$ be the span of the corresponding columns. For any such space $V$, read the rows from top to bottom and let $P(V)$ be the set of indices of the rows at which the rank of the projection increases; we call it the pivot set. The pivots are exactly the possible positions of the first nonzero coordinate of a nonzero vector. Hence the pivot set of a subspace is contained in the pivot set of the larger space, and taking coordinates on $P(V)$ is an isomorphism from $V$ onto the corresponding binary coordinate space. Write $P_S=P(V_S)$.

For a contiguous group of rows $d$, let $L_d(V)$ be the image on $d$ of the vectors of $V$ that vanish on all rows before $d$. Its dimension is $|P(V)\cap d|$, and taking values at these pivots is again an isomorphism. If $V\subset W$ and the dimensions differ by one, then in any partition into contiguous blocks exactly one block has a strictly larger image, larger by one dimension.

### 2.1　The fixed local table

We use [the binary table of Wu v4](https://github.com/deletfsi/cap-set-growth-constant/blob/39a732e2b70092dc748e480d9ffdb79ef74fb9a7/versions/v4/FlagTable.lean) (MASKS in the checker verify.py in this directory). The window consists of five blocks of widths $(1,2,2,1,1)$. The five images $L_d$ form a profile $p$. In a one-dimensional block, 0 and 1 denote the zero space and the whole space. In a two-dimensional block, 0, 1, 2, 3, 4 denote the zero space, the three lines spanned by $(1,0),(0,1),(1,1)$, and the whole space. The index of a profile is the inner product of its five digits with $(1,2,10,50,100)$.

Each set bit of the table represents a one-dimensional extension from this profile to another profile. The starting bits of the five blocks are $0,1,4,7,8$. Extensions from zero to the three lines use the first three bits of the block, in that order; every other extension, being unique, uses the first bit of the block. The directed edges listed by the table are called selected edges. The following finite facts are confirmed by check_flags in the checker.

1. The table has 114 edges. For a fixed lower end, there are at most two possible upper ends, and their changes are in the same block. **The same holds for a fixed upper end**, for the lower ends of its incoming edges and the changing block.
2. For each profile $p$ of total dimension at most 2, take all its one-dimensional extensions as vertices. Between distinct vertices $a,b$, draw an arc $a\to b$ whenever $a\to a\vee b$ is a selected edge, where $\vee$ is the blockwise sum of spaces. This graph has no directed triangle. If two vertices are joined by arcs in both directions, their changes relative to $p$ are in the same block.

### 2.2　Acceptance rule and probability

Let a word with one zero have its zero at position $i$ and $h_0$ plus signs. If $h_0<3$, first flip all signs. Let $S$ be the set of plus signs after this step and $h=|S|\ge3$. The word gives the edge $S\subset U=S\cup\{i\}$. Read up to the $(h-3)$-th pivot of $V_S$ (nothing is read when $h=3$). Require that on this prefix $V_U$ and $V_S$ have the same pivots. Immediately after it, in a window of seven rows, require that their profiles form a selected edge. On an accepted edge, the first $h-3$ pivots of the two ends agree one by one. Since $h$ can be read off from the dimension of the lower end, or from the dimension of the upper end minus one, either end alone determines where the prefix ends, and the outgoing or incoming edges of the table then determine the changing block $d$.

When the prefix still has dimensions $\ell,\ell+1$ left, the next row lowers both dimensions, neither of them, or only that of the upper end with probabilities $1-2^{-\ell},2^{-\ell-1},2^{-\ell-1}$ respectively. The third case is rejected. Ignoring the repeated steps that lower neither, the prefix is passed with probability

$$
 \prod_{\ell=4}^h\frac{1-2^{-\ell}}{1-2^{-\ell-1}}\ge 15/16.
$$

The remaining nested spaces have dimensions 3 and 4. In a compatible basis, the values of the seven-row window on the four basis vectors are 28 independent uniform bits. For each lower-end profile $p$, let $r_j$ be the dimensions of its blocks, $r$ their sum, and $f_j$ the number of non-pivot rows after block $j$. The number of subspaces of the seven-dimensional ambient space with this profile is $2^{\sum_j r_j f_j}$. Indeed, fix a canonical basis of the image of each block and eliminate block by block; each basis vector can then be filled freely at the non-pivot rows of the later blocks. The first three columns span a given space in $\prod_{i=0}^{r-1}(8-2^i)$ ways. If the fourth column is to raise the dimension in block $d$ in a prescribed direction, then after the existing pivots are eliminated it has a uniquely prescribed nonzero quotient vector on that block and arbitrary values at the later non-pivots, which gives $2^{r+f_d}$ ways. Adding the product counts over the selected edges of the table gives $90979456$. Each given word with one zero is therefore accepted with probability at least $(15/16)\,90979456/2^{28}=\eta$.

### 2.3　Excluding cycles of three words with one zero

Suppose three words sum to zero coordinatewise and have equal coordinate sums $\pi$ in $\mathbb F_3$. If two of the zero positions coincide, the three words are equal. Otherwise the three zero positions are distinct, and the three words agree at all other positions. Their original numbers of plus signs differ by at most 2 and are congruent modulo 3 by $\pi=2h_0-(b-1)$, so they are equal. The three words therefore use the same sign orientation. Each of the three special positions carries one plus sign, three plus signs in all, so each word has one plus sign, one minus sign and one zero at these three positions.

So if all three words are accepted, there are three lower ends $V_i=V_{A\cup\{i\}}$ ($i$ running over three distinct positions, indexed cyclically below) and upper ends $W_i=V_i+V_{i+1}$, and all three edges $V_i\to W_i$ pass the rule. Let $K=V_A$. Up to the earliest end of a prefix, $V_{i+1}\subset W_i$ gives $\operatorname{rk} V_{i+1}\le\operatorname{rk}W_i=\operatorname{rk}V_i$ for every truncation, where rank means the rank of the projection onto that truncation. Going around the cycle gives equality, so the three prefixes end at the same time.

First suppose that the three lower-end window profiles are equal. Then the three selected changes are in the same block $d$. Before $d$, all $V_i,W_i$ project onto the same space $D$, by inclusion and equality of dimensions. Let $L=L_d(V_i)$. Sending the values of a vector of $V_i$ before $d$ to its values on block $d$ modulo $L$ gives a well-defined linear map $g_i$ with domain $D$. The image of $g_i+g_{i+1}$ is exactly $L_d(W_i)/L$. These images lie among at most two binary lines, so there is a linear form taking the value 1 on the nonzero vectors of each of them. Composing gives three pairwise distinct binary linear forms. But they agree on the projection of $K$ before $d$, which has codimension at most one in $D$ and so has at most two extensions, a contradiction.

In the remaining case, the new pivot of each $V_i$ relative to $K$ lies in the window. If one of them lies in the prefix, then, since the prefix pivots agree, all three gain their dimension there, and all windows are equal to that of $K$. If it lies after the window, the projection of $V_i$ up to the end of the window equals that of $K$, and $W_{i-1}$ cannot extend $V_{i-1}$ within the window.

Now the total window dimension of $K$ is at most 2. The three lower ends give three vertices of the graph of Section 2.1. When adjacent vertices differ, the upper-end profile contains their blockwise sum, and this sum already reaches the largest possible total dimension of the upper end, so equality holds and the corresponding arc is present. Three pairwise distinct vertices would give a directed triangle. If exactly two coincide, the two spaces add the same direction in the same block relative to $K$, and their projections agree up to the end of that block (first clear the earlier part by subtracting vectors of $K$). A selected extension between them can only occur in a later block. But the repeated vertex and the third vertex are joined by arcs in both directions, so by Section 2.1 both extend $K$ in the same block, and hence the other selected extension from the repeated vertex is in that block. This contradicts the property that the lower end determines the changing block.

## 3　Checks at both ends for words with no zero

### 3.1　The pivot code

A word with no zero is represented by its set of plus signs $X$. It is accepted only if $5\le k=|X|\le b-5$ and $P_X$ belongs to the following code $\mathcal C_k$. Take the first $k-4$ rows, and then four of the next eight rows. Number these eight rows by the binary representations of $0,\ldots,7$; the four chosen rows form an affine plane of $\mathbb F_2^3$. This is [the fourteen-plane code of Wu v3](https://github.com/deletfsi/cap-set-growth-constant/blob/39a732e2b70092dc748e480d9ffdb79ef74fb9a7/versions/v3/METHOD.md). Distinct planes meet in at most two points, so distinct codewords have symmetric difference at least 4. Hence, for fixed $k$, the result of adding or deleting one row comes from at most one codeword of $\mathcal C_k$. By convention $\mathcal C_k$ is empty outside this range.

For fixed $X$, the probability that the pivots are exactly $p_1<\cdots<p_k$ is

$$
 \prod_{j=1}^k(1-2^{-j})\,2^{-\sum_{i=1}^k(p_i-i)} .
$$

When $i-1$ pivots have been read, each skipped row costs a factor $2^{-(k-i+1)}$, which gives exactly the shift exponent above. The shift factors of the fourteen codewords sum to $72785/65536$. Bounding the product below by the product of its first 32 factors times $1-2^{-32}$ (the loss from the tail is at most the sum of the remaining geometric series), and removing the two tails of the binomial distribution, a proportion of at most $2\sum_{i=0}^4\binom{131}{i}/2^{131}$, the average acceptance rate of words with no zero exceeds $B$. Each of the two tail probabilities is nonincreasing in $b$. The exact rational comparisons are in check_flags.

### 3.2　Mixed lines

Give the accepted words with no zero colour 0, and the accepted words with one zero colour $(-1)^{f(S)+g(U)}$, where the two bits depend only on the lower end and the level, and on the upper end and the level, respectively. We show below that the two bits can be chosen so that, whenever three accepted words sum to zero coordinatewise and have equal $\pi$, their colours also sum to zero, and if the colours are equal the three words are equal.

For words with no zero this holds coordinatewise, and the case of three words with one zero has been proved. If exactly one word has a zero, the other two words differ only at that position, where they have opposite signs, so their values of $\pi$ differ. In the remaining case the two words with one zero have distinct zero positions $i,j$. The word with no zero has equal signs at these two positions: at all other positions the three words agree, while at $i,j$ the other two words take a zero and the negative of the other sign, and their values of $\pi$ are equal. So only the following two kinds of pairs of edges occur.

* If $i,j\in X$, the common lower end is $S=X\setminus\{i,j\}$, and the upper ends are $U_1=X\setminus\{i\}$, $U_2=X\setminus\{j\}$.
* If $i,j\notin X$, the common upper end is $U=X\cup\{i,j\}$, and the lower ends are $S_1=X\cup\{i\}$, $S_2=X\cup\{j\}$.

Since $k\ge5$, all these edges are oriented by their sets of plus signs. The first kind only needs $g(U_1)\ne g(U_2)$, the second only $f(S_1)\ne f(S_2)$, and the two requirements do not interfere. Below we write $L_d(S)=L_d(V_S)$. All choices concerning images are made in a fixed order, for example by taking the one with the smallest binary index. If no codeword is decoded, or the local shape required by the readings below does not occur, the corresponding bit is 0.

### 3.3　The bit read at the upper end

Given an upper end $U'$, try to add one row to $P_{U'}$ so as to obtain a codeword of $\mathcal C_{|U'|+1}$; if this succeeds, the added row $e$ is unique. The changing block $d$ and the allowed lower-end images are determined by the upper end. Consider the case of a common lower end above; both decodings give the codeword $P_X$.

If $e$ is in $d$, the dimensions of $L_d(S)$, $L_d(U')$, $L_d(X)$ are $0,1,2$. The two upper-end lines are distinct. Indeed, up to the start of $d$ the projections of both upper ends equal that of the lower end, so clearing the earlier part of any upper-end vector with lower-end vectors gives $L_d(X)=L_d(U_1)+L_d(U_2)$. Replacing this line by zero in the upper-end profile recovers the lower-end profile. Let $g(U')\in\{0,1\}$ be the index of the line among the at most two lines allowed over this lower end.

If $e$ is outside $d$, the images of the two upper ends on $d$ both equal $L_d(X)$, and their pivot sets agree as well, since outside $d$ they are those of $S$. The images on the other four blocks also equal those of $S$, so the two decodings see the same upper-end profile, the same added row $e$ and the same set of candidate lower-end images. Choose a vector $w$ in this common upper-end image outside all allowed lower-end images. This is possible, since two proper subspaces cannot cover a vector space. Take the unique vector of $V_{U'}$ that has the values of $w$ at the pivot rows in $d$ and zero at all other pivots. It vanishes before $d$, so on $d$ it is indeed $w$. Define $g(U')$ to be its value at row $e$. If the two readings were equal, the two vectors would agree on all of $P_X$, hence be equal in $V_X$, and so lie in $V_{U_1}\cap V_{U_2}=V_S$, contradicting $w\notin L_d(S)$.

### 3.4　The bit read at the lower end

Given a lower end $S'$, try to delete one row from $P_{S'}$ so as to obtain a codeword of $\mathcal C_{|S'|-1}$; if this succeeds, the deleted row $e$ is unique. Consider the case of a common upper end; both decodings give $P_X$.

If $e$ is in $d$, the dimensions of $L_d(X)$, $L_d(S')$, $L_d(U)$ are $0,1,2$. Before $d$ both lower ends have the same projection as $X$, so the two lower-end lines span the upper-end plane. Replacing this line by the whole plane recovers the upper-end profile. Let $f(S')$ be the index of the line among the at most two lines allowed under this upper end.

If $e$ is outside $d$, the images of the two lower ends on $d$ both equal $L_d(X)$, and their pivot sets agree as well, since outside $d$ they are those of $U$. The images on the other four blocks also equal those of $U$, so the two decodings see the same lower-end profile, the same deleted row $e$ and the same set of candidate upper-end images. Choose a linear form $\ell$ on the block that vanishes on the common lower-end image and does not vanish identically on any allowed upper-end image. It suffices to give the value 1 to the nonzero vectors of at most two binary lines in the quotient space. Take the unique vector $v$ of $V_{S'}$ whose pivot coordinates form the unit vector at $e$. Define $f(S')=\ell(v|_d)$.

The two vectors $v_1,v_2$ so obtained are different; otherwise the common vector would lie in $V_X$ and vanish on $P_X$, so it could not be 1 at $e$. Hence $v_1+v_2$ is a nonzero vector of $V_U$ that vanishes on the common lower-end pivot set. The only additional pivot of the upper end is in $d$, so this vector vanishes before $d$, and on $d$ it lies in the upper-end image but not in the lower-end image. Since these two images differ by one dimension, $\ell$ takes the value 1 on it, and the two readings differ.

In both branches above, as soon as one edge has $e$ in $d$, the dimension relations force the other edge to have it in $d$ as well. All readings are determined locally by their own endpoints, so the two words with one zero on a mixed line have opposite colours. This proves the required colour property.

## 4　The weighted recursion

Make the above choices independently for $m$ blocks of length $b$, and in each block also swap the two nonzero colours independently with probability $1/2$. The expected total weight of the words with one zero is at least $\eta bx$, so the expected weight of each given nonzero colour is at least $\eta bx/2$. The expected weight of colour zero is at least $B$.

Let $y=B/(\eta bx)$. Require the colour string to lie in a cap of length $m$ of largest total weight for zero weight $y$, and call this largest total weight $F_m(y)$. Further require the string of the values of $\pi$ of the blocks to lie in an independent, uniformly random translate of an ordinary largest cap of length $m$. For any zero-sum triple, the latter condition first forces the values of $\pi$ to agree in every block, then Section 3 forces the colour strings to sum to zero, so the colour strings are equal. Equal colours in a block force the original words to be equal. The resulting set is a cap, and its expected total weight is at least

$$
 \frac{r(m)}{3^m}(\eta bx)^m F_m(y).
$$

Taking $m$-th roots and letting $m\to\infty$ gives (1). Here the zero positions of different blocks may form sunflowers; the exclusion of lines uses the two check bits on the actual sets of plus signs of each edge.

Let $0<z\le C_4$. Fix $c=131$ and write $a=z\eta bx/3$, $w=zcB/(3bx)$. Inequality (1) first gives $F(x)^b\ge aF(y)$. Applying it with block length $c$ once to $y$ and once to $y'=B/(\eta cy)$ gives

$$
 F(y)^c\ge wF(y'),\qquad F(y')^c\ge aF(y).
$$

Hence, for any $R>0$,

$$
 (R^b/a)^{c^2-1}<a w^c\quad\Longrightarrow\quad F(x)>R. \tag{2}
$$

## 5　Seven-dimensional alphabets

For a finite subset $A\subset\mathbb F_3^d$, let $\kappa(A)$ be the limit of the $m$-th root of the largest size of a cap in $A^m$. If $0<r<\kappa(A)$, then for every $m\ge0$ there is a cap of size at least $c_A r^m$, where $c_A>0$ does not depend on $m$. This follows at once from the limit and finitely many small $m$.

If $A$ is split into three colour classes, the colours also sum to zero on zero-sum triples, the two nonzero classes each have capacity at least $V/2$, and the zero class has capacity at least $Z$, then

$$
 \kappa(A)\ge V F(Z/V). \tag{3}
$$

Indeed, first multiply the three bounds by $1-\epsilon$ and take an optimal cap of colour strings for the weight $Z/V$. For each string, group the positions of each colour, take a cap in each of the three classes, form the direct product, and take the union over the strings. A zero sum forces the colour strings to be equal, and then forces the words to be equal within each class. Counting gives at least $c_A'((1-\epsilon)V)^m F_m(Z/V)$, where the product of the three small constants does not depend on the string. Taking roots, passing to the limit and letting $\epsilon\downarrow0$ gives (3). Moreover, if $j$ points lie on no nontrivial line, grouping by the positions and values at which they occur and taking caps on the remaining positions, the binomial expansion allows $j$ to be added to the remaining capacity, because under a zero sum these positions and values must be the same in all three words.

The point sets are those of [Table 4 in Appendix B of Lu and the sets following it](https://arxiv.org/pdf/2611.30110#page=19); the data are given in full in SEED and check_alphabets of verify.py. A point $v$ is encoded as $\sum_{j=0}^6 3^j v_j$. Bit $k$ of the $i$-th mask ($i=0,1,2$) in row $j$ of SEED says whether $243j+81i+k$ belongs to $T$. Set

$$
 U=\mathbb F_3^7\setminus(-T-T),\quad
 M=T\cup E\cup C\cup\{4,972,1952,8,976,1944\},
$$

where $E=\{9,18,81,162\}$ and $C=\{247,494,733,973,975,980,1222,1466,1706,1946,1948,1950\}$. The program computes the unique third point for each pair of points and checks $|U|=200$, $|M|=182$ and $(-M-M)\cap U=\varnothing$. Each colouring below is checked on all nontrivial lines. Once the zero class is fixed, the other two points of a line through it must have opposite signs, and the three points of a line with no zero-coloured point have the same sign. Propagating these equalities gives the colourings in the program.

Let $s,v,p,q$ each satisfy (2) with the parameters of the following table, where $D=12+44s$ and $N=48+2Dv$.

| $R$ | $x$ | $b$ |
|---|---|---:|
| $s$ | $1/22$ | 249 |
| $v$ | $1/D$ | 637 |
| $p$ | $(4+4z)/N$ | 141 |
| $q$ | $1/16$ | 181 |

* $U$ has 64 isolated points. Among the other points, the 8 points lying on 10 lines form the zero class, and the other two classes have 64 points each. All three classes are caps. (3) gives $\kappa(U)\ge64+128q$.
* $M$ has zero class $E\cup C$. Within this class $E$ is isolated, and on $C$ the value $v_1+v_6$ takes all three values on every line, each value having four preimages. Take the full preimage of an ordinary largest cap of length $m$ under this map applied coordinatewise. A zero-sum triple in the preimage first has equal image strings, and then, since every nontrivial line takes all three values, the three words are equal. The preimage, of size $4^m r(m)$, gives $\kappa(C)\ge4C_4$, and hence $\kappa(E\cup C)\ge4+4z$.
* The two nonzero classes of $M$ have 83 points each. Remove the 24 points of each class that are isolated within it, and split the remaining 59 points as $29,1,29$, with zero class 1952 on the positive side and 976 on the negative side. Each group of 29 points consists of 6 isolated points and 11 lines through a common centre. Give the centre colour zero and the two other points of each line the two signs. (3) gives each group capacity at least $6+22s$, so each set of 59 points has capacity at least $Dv$ and each class of 83 points at least $24+Dv=N/2$. Applying (3) again gives $\kappa(M)\ge Np$.

## 6　From the two capacities to ordinary caps

We use [the parameters of Wu's 28-step closed walks](https://github.com/deletfsi/cap-set-growth-constant/blob/39a732e2b70092dc748e480d9ffdb79ef74fb9a7/versions/v1/METHOD.md). Let $b_l$ denote binary digit $l$, the lowest digit being digit 0. The atoms are the following integers, divided into six regular classes and a special class.

| Class | Atoms | First threshold | Second threshold |
|---|---|---:|---:|
| 0 | 18 | 2 | 13 |
| 1 | 46, 78, 198, 170, 226 | 2 | 8 |
| 2 | 156, 116, 180, 120, 216 | −4 | 1 |
| 3 | 39, 135, 75, 139, 99 | 3 | 1 |
| 4 | 29, 85, 57, 177, 209 | −3 | −6 |
| 5 | 109, 173, 205, 229, 233 | −3 | −1 |
| special | 236 | | |

Set $i=b_0,\ j=1-b_1,\ h=1-b_4,\ P=3(i+j)-2,\ Q=|i-j|-2h(i+j-1)$. The first 14 steps go $i\to j$ with score $(4P-2(i-j),3Q-4(i-j))$. The last 14 steps go $1-j\to1-i$ with score $(3Q,4P)$. The first and last ports, and adjacent ports, must match. Closed walks containing the special atom are always taken; any other closed walk is taken only if each of its two total scores is at least the corresponding threshold of its first atom.

**Synchronization.** If three taken closed walks never have exactly two 1s among bits 2 to 7 at any step, then the three closed walks are equal. To prove this, let $s_t$ be the ordinary integer sum of the starting points of the three walks at step $t$, indexed cyclically. check_atoms verifies that every compatible triple of atoms has the following two properties.

1. If the atoms are not all equal, then $s_t=2$ or $s_{t+1}=1$.
2. If $s_t=s_{t+1}=j'\in\{1,2\}$, then there is no special atom and the sum of the three $j'$-th scores is nonpositive. At the first step, the sum of the three corresponding thresholds is positive.

If $s_t=2$ at some step, the atoms of the previous step cannot all be equal, and tracing backwards gives 2 all the way around. If there is no 2 but at some step the atoms are not all equal, the sum at its end is 1, and going forward gives 1 all the way around. Both contradict the condition on the total scores, so synchronization holds.

**Nesting.** Bits 2, 3, 5, 6, 7 each stand for a seven-dimensional position, which uses $M$ for 1 and $U$ for 0. Bit 4 is a scalar position, which uses zero for 1 and $\pm1$ for 0. Each level deletes the scalar of its first step and takes the $h$ of that step as its output colour, and bit 5 of its last step is replaced by the output colour of the inner level. Each level keeps $139$ seven-dimensional positions and $27$ scalars, $1000$ dimensions in all. The input colour of the innermost level and the output colour of the outermost level are both fixed to 0.

For three actual vectors summing to zero, no kept position can have exactly two 1s. From the inside out: if the inner colours do not have exactly two 1s, the output colours of the present level cannot have exactly two 1s either, since otherwise the restored bit 4 of the first step has exactly one 1, synchronization forces the closed walks to be equal, and this is a contradiction. Then from the outside in, starting from equal output colours, synchronization applies at every level, so the closed walks are equal at every level. The kept scalars are equal as well.

Fix the number of levels and the whole string of closed walks; take one cap on all $M$ positions together and one cap on all $U$ positions together, and form the direct product with free choices of all kept scalars. Take the union over the strings of closed walks. The argument above excludes lines between different strings, and also excludes repeated representations (take the representation of one point three times, allowing different representations). Within one string, the direct product takes care of lines.

**Counting.** For $0<X<Np$ and $0<O<64+128q$, give the kept $M$ and $U$ positions the weights $X$ and $O$, and each kept scalar the weight $1+h$. Let $K_{\alpha\delta}$ be the total weight of the taken closed walks with output colour $\alpha$ and inner input colour $\delta$. By Section 5, the construction with $n$ levels gives $r(1000n)\ge c_0(K^n)_{00}$, since each of the two kinds of positions is grouped only once, with a constant $c_0>0$ independent of $n$. When all entries of $K$ are positive, $(K^n)_{00}^{1/n}\to\rho(K)$. Indeed, the two eigenvalues of a positive $2\times2$ matrix satisfy $\lambda_+>\max(K_{00},K_{11})$, $\lambda_-<\min(K_{00},K_{11})$ and $\lambda_+>|\lambda_-|$, and the coefficient of $\lambda_+^n$ in $(K^n)_{00}$ is $(K_{00}-\lambda_-)/(\lambda_+-\lambda_-)>0$. Therefore

$$
 C_4\ge \rho(K)^{1/1000}. \tag{4}
$$

## 7　Integer certificate

[verify.py](verify.py) in this directory uses only the Python standard library. Running `python3 -I -B verify.py` checks the finite data above and the following table. All decimals in the table are exact rationals.

| $z$ | $s$ | $v$ | $p$ | $q$ | $X$ | $O$ | target $t$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 1.0035460262314 | 1.0013881008206 | 1.0057690398289 | 1.0048787153601 | 161.39369675 | 192.62447556 | 2.229 |
| 2.229 | 1.0039863924292 | 1.0015593062833 | 1.0070672748188 | 1.0054853775003 | 161.66047314 | 192.70212832 | 2.229709 |
| 2.229709 | 1.0039876846115 | 1.0015598085901 | 1.0070711124520 | 1.0054871577980 | 161.66126071 | 192.70235619 | 2.229710563 |

rate_test rounds $R^b/a$ up to the grid $10^{-22}$ and then checks (2). weight_matrix multiplies $2\times2$ matrices step by step; each atom contributes the product of its position weights to the matrix entry given by its start and end points, the walk is required to return to its start, and the walks are counted separately by output colour and inner input colour. It first counts all closed walks, and then, for the regular atoms, performs two multiplications of Laurent polynomials, whose exponent is the respective score, with the threshold subtracted at the first step. In each, the total weight of the terms with negative exponent is taken, and both are subtracted from the total; the resulting matrix $L$ is entrywise at most $K$. In the computation $X$ and $O$ are both multiplied by $10^8$, and the common denominator of every closed walk is $10^{8\cdot139}$.

Rounding $10^{12} L/t^{1000}$ down entrywise gives, row by row,

$$
\begin{pmatrix}488018648960&770773758239\\428492322648&698373683602\end{pmatrix},\quad
\begin{pmatrix}414318427036&654171111911\\364271609309&593545055075\end{pmatrix},\quad
\begin{pmatrix}414216458040&654009518346\\364183405711&593400865342\end{pmatrix}.
$$

Each matrix $J$ is strictly positive and satisfies $\det(10^{12}I-J)<0$, so $\rho(J)>10^{12}$. Monotonicity for positive matrices and (4) give $C_4>t$. Starting from $C_4\ge2$, given by $\{\pm1\}^n$, and applying the rows in turn gives $C_4>2.229710563$. $\square$
