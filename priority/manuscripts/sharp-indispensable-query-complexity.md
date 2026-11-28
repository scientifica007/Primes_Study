# Sharp Multiplication-Table Query Complexity for Indispensable Elements in Finite Monoids

**Research manuscript, version 1.21 — 28 November 2026**

Relational Primality research project. Draft for mathematical review; author list, affiliations and contribution statement to be confirmed before public submission. Not externally refereed.

**Source-evidence correction (v1.11).** The [current provenance record](../reviews/P03-Pin-2026-full-text-surjective-stabilizers-2026-11-24.md) supersedes earlier assertions of source retrieval, visual inspection, and negative literature searches that cannot be substantiated by the available retrieval trace. The directly supplied Chang and Pin texts and the newly retrieved Hall–Munn and East–Higgins excerpts are confirmed. Other references below remain bibliographic leads until independently reverified. Exact attributions and prior-art comparisons based on those unverified reviews are provisional. The mathematical proofs are intended to stand independently of this evidence correction.

**Supplementary source-evidence correction (v1.19).** Earlier v1.15–v1.18 web-search assertions and result citations lack independently verifiable retrieval traces in the current context. Treat them as unverified historical assertions, not confirmed source reviews. The [current audit](../reviews/P03-L4-joint-saturation-two-plans-2026-11-28.md) records actual new searches and re-execution of all four predecessor certificates. The v1.11 correction remains controlling. No historical priority verdict.

## Abstract

Let $M$ be a finite labelled monoid of order $n$. An element is indispensable if it belongs to every subset generating $M$ by nonempty products. We study the deterministic multiplication-table query complexity of deciding whether indispensable elements exist and of counting them. The supplied side data consist of a designated nonempty proper ideal, its labelled Rees quotient, every product involving the ideal, all labelled principal left and right ideals, and the rank and number of minimum-cardinality generating subsets. Computation on these data is unrestricted. We prove that the worst-case query complexities of both tasks, adaptive and nonadaptive, are $n^2/16+o(n^2)$. The upper bound combines an invariant local generating-set decomposition with a prime-factor-count identity, regular localization of witnesses for nonregular Green classes, and a weighted graph inequality that accounts for the interior target classes. The lower bound uses two rectangular bands and a null ideal with target class sizes $1,4,2,2$. Two promised families have identical side data and complete inclusion-minimal generating-set size enumerators but opposite emptiness verdicts. A padding construction yields lower bounds at every sufficiently large order. More generally we give an upper bound for recovering the presence statuses of selected nonregular classes of prescribed minimum size. When one, two or three further ordinary generating-set coefficients are supplied, a non-equivariant rectangular-band construction gives matching sharp leading coefficients 1/24, 1/32 and 1/32 respectively (Section 8). For every fixed number of additional coefficients, the cardinality problem has sharp leading coefficient $1/(4s_L)$, where $s_L$ is a finite arithmetic collision threshold (Section 9). The emptiness problem is distinguished from cardinality for the remaining open levels. At L=4,5, grouped-exit compression and refined graph charges prove that the worst-case deterministic emptiness coefficient is strictly smaller than the sharp cardinality coefficient 1/36 (Section 11). For $L=4,5$ the sharp decision coefficient on sequences with sublinear ideal size is $1/40$, obtained by generator-class sweeps (Section 12). A linear small-region sweep charge improves the uniform unrestricted decision bound to $(1-1/15000)^2/36$ and the sublinear-ideal remainder to $O(n^{3/2}\sqrt{|K|})$ (Section 13). A six-coordinate weighted plan and hybrid mixed-region charge improve the unrestricted decision bound to $(1-11/39500)^2/36$; sublinear relevant target mass (or sublinear weighted canonical edge count) suffices for the sharp upper leading coefficient relative to the exterior mass, even without a sublinear ideal (Section 14). A weighted triangle charge for double-role vertices of the small-dimension region reduces the clipped graph surcharge to $5\eta/6$ and localizes the residual cost to exceptional area-nine blocks, improving the unrestricted upper coefficient to $(1-11/18500)^2/36$ (Section 15). Local generator sweeps and sharper quadratic charging reduce the clipped surcharge to $5\eta/9$, or $\eta/2$ in an integrated sweep graph, and improve the unrestricted upper bound to $(1-1/1150)^2/36$ (Section 16). Selective exceptional charging absorbs the small residual edges and bounds the large ones by a two-mass inequality, proving the unrestricted upper coefficient $211/7920$ symbolically (Section 17). Joint optimization with two sufficient query plans, a refined small-exception budget and an exact four-dimensional covering certificate improve the unrestricted upper coefficient to $33/1250$ (Section 18). Four exceptional/opposite canonical edges can coexist even in compatible monoids with opposite emptiness verdicts; a disjoint target-budget refinement reduces the unrestricted decision upper coefficient to $261/10000$ (Section 19). Grouped functional-graph exits reuse higher generator classes across canonical blocks with a common endpoint, improving the unrestricted decision upper coefficient to $129/5000$ (Section 20).

**Keywords:** finite monoids; indispensable generators; Green relations; multiplication-table oracle; generating-set enumerators; deterministic query complexity.

## 1. Introduction and model

Generating subsets of finite semigroups are commonly studied through Green's relations, principal factors and maximal subsemigroups; see Howie [1], Gray [2], and Donoven, Mitchell and Wilson [3]. Indispensability is the classical notion of irreducibility in universal algebra: see Schmid [8, Section 3, Fact 3.1], Bergman and Slutzki [9, Proposition 3.8], and Lipparini [10, Section 2]. We use the binary reduct, without a nullary identity symbol. Bergman and Slutzki [9, Proposition 3.9] study the space complexity of testing this predicate for a designated element given the complete operation tables. Here we ask an information question rather than a running-time or space question. A multiplication table is not given in full, but certain structural and generating-set information is supplied. How many additional entries must be learned to decide whether the intersection of all generating subsets is empty?

The Cayley semigroup membership problem [4] takes the entire table as input and measures computational complexity. Chang [5, Corollary 24, p. 157] establishes quadratic-order hardness of even approximate Cayley-table recovery in finite commutative aperiodic monoids. His Section 4 construction places independent unknown outputs in unordered pairs of high labels, with products of three nonidentity elements collapsing to a fixed label. The operation-table oracle and the independent-information lower-bound method thus have clear precedents. Our task instead concerns an exact emptiness predicate and a counting predicate with explicitly specified side data. The distinction is substantive: every finite aperiodic monoid has a trivial unit group, hence its identity belongs to every positive-word generating subset (a product equal to the identity can contain only units). Thus Chang's aperiodic promise has a constant nonempty verdict for our decision task. The full-text [source comparison](../reviews/P03-Chang-2014-full-text-comparison-2026-11-24.md) also gives an anchored specialization of his construction with fixed labelled principal ideals and generating statistics, quadratic exact table-learning cost, and zero-query recovery of the entire indispensable set. It illustrates that a table-recovery lower bound does not imply our balanced decision lower bound. Zumbrägel, Maze and Rosenthal [6, Definition 3 and Lemma 6] already formalize operation learning as decision trees on a supplied family of possible operations. Their trees distinguish every possible table, whereas ours need distinguish only different predicate values. The [comparison with their work](../reviews/P03-Zumbragel-Maze-Rosenthal-2008-comparison-2026-11-24.md) proves a separate elementary contrast: even the stronger metadata and complete generating-set enumerators permit exact table learning to have worst-case leading coefficient one, while the sharp decision/count coefficient here is 1/16. It also describes a generator-column reconstruction bound from the known quotient, a specialization of classical generator-based recovery. Ergün et al. [7, Section 4.4, Theorems 53–54 of the author manuscript] also establish quadratic-order lower bounds for exact algebraic property decision, using unexamined table blocks. The present problem differs in the associative promise on both verdicts and in the fixed structural and statistical side data. The [related source comparison](../reviews/P03-spot-checkers-irreducibles-priority-2026-11-24.md) additionally distinguishes exact decision from distance-gap testing on our balanced lower-bound family. The ideal-extension viewpoint is classical: Grillet and Petrich [11, Definition 1.1 and Theorem 1.2, pp. 494–495] give the canonical homomorphism into the translational hull, and their Theorem 4.1 reconstructs extensions of weakly reductive ideals. We allow non-weakly-reductive ideals and study the information needed for generating statistics and predicates rather than reconstructing all entries. These distinctions delimit the result; the present manuscript makes no assertion of historical priority over all existing oracle models.

Let $M$ denote the labelled carrier as well as a compatible monoid structure on it. Let $\langle S\rangle$ be the set of products of **positive** length over $S\subseteq M$; thus $\langle\varnothing\rangle=\varnothing$. In particular, the identity is not supplied as a free generator. Define
$$
E(M)=\bigcap_{\langle S\rangle=M}S,\qquad
r(M)=\min_{\langle S\rangle=M}|S|,
$$
and let $g_j(M)$ be the number of generating subsets of cardinality $j$. Let $H_M(w)=\sum_j h_jw^j$ count inclusion-minimal generating subsets by size. We have $h_r=g_r>0$; the terms “minimum-cardinality” and “inclusion-minimal” are not interchangeable in general.

The **reduced side data** are:

1. A labelled carrier of size $n$, with a designated nonempty proper ideal $K$.
2. The full labelled Rees quotient $M/K$ with the quotient map, collapsing precisely $K$ to its zero.
3. Every product having at least one factor in $K$.
4. The labelled sets $Mx$ and $xM$ for every $x\in M$.
5. The integers $r$ and $g_r$.

We promise these data arise from at least one associative monoid. A query specifies an ordered pair $(x,y)$ and returns the label of $xy$. Only queries are charged; all computation on supplied data and replies, including exhaustive enumeration of compatible tables, is free. A nonadaptive algorithm fixes its queries before receiving replies.

We also consider the stronger side data obtained by including the entire polynomial $H_M$, all labelled two-sided principal ideals, unit actions, regularity and idempotence data, and the multiplication tables restricted to every proper principal ideal. The stronger data may only decrease the optimal query cost. The polynomial $H_M$ supplies $r$ and $g_r$, even if they are not separately given.

Write $D_{\rm dec}(n)$ and $D_{\rm count}(n)$ for the worst-case optimal deterministic query costs, over all consistent side-data fibres of order $n$, of deciding $E(M)=\varnothing$ and finding $|E(M)|$, respectively. Superscript $\mathrm{na}$ denotes nonadaptive cost. A fibre is the finite family of all monoid tables compatible with the supplied information.

**Theorem 1 (sharp leading coefficient).** For either the reduced or the stronger side-data model, each of the four quantities
$$
D_{\rm dec}(n),\quad D_{\rm count}(n),\quad
D_{\rm dec}^{\rm na}(n),\quad D_{\rm count}^{\rm na}(n)
$$
is $n^2/16+o(n^2)$. More precisely, for $n\ge23$ and $\delta=n\bmod 2$, each is bounded below by
$$
\left\lfloor\frac{(n-14-\delta)^2}{16}\right\rfloor-1-\delta
$$
and above by $n^2/16+O(n^{5/3})$, with a uniform implied constant.

The theorem determines the ordinary limit along all sufficiently large integer orders. It does not determine the exact optimum at each finite order, the optimal cost for recovering the labelled set $E(M)$, or randomized query complexity.

## 2. Algebraic preliminaries

For $x,y\in M$, write $x\mathrel{\mathcal L}y$ if $Mx=My$, $x\mathrel{\mathcal R}y$ if $xM=yM$, and $x\mathrel{\mathcal J}y$ if $MxM=MyM$. Put $\mathcal H=\mathcal L\cap\mathcal R$ and write $J_x$ for the $\mathcal J$-class of $x$. The order $J_x\le J_y$ means $MxM\subseteq MyM$. Strict inequality is denoted by $<$.

We use the following standard finite-semigroup facts (see [1], Chapter 2).

- Stability: if $xy\mathrel{\mathcal J}x$, then $xy\mathrel{\mathcal R}x$; if $xy\mathrel{\mathcal J}y$, then $xy\mathrel{\mathcal L}y$.
- In a finite monoid, $\mathcal D=\mathcal J$. Each such class has a rectangular array of $\mathcal H$-classes of equal cardinality. In particular, for $x\in J$,
  $$|\mathcal L(x)|\,|\mathcal R(x)|=|J|\,|\mathcal H(x)|.$$
  The sizes of the three kinds of classes are constant throughout $J$.
- Regularity ($xux=x$ for some $u$) is constant on each $\mathcal J$-class. A regular class contains an idempotent, and each element of a nonregular class has no product with another member that stays in that class.

For clarity, the last product assertion follows directly from stability: if $a,b,t=ab$ belong to one class, then $t\mathrel{\mathcal R}a$ and $t\mathrel{\mathcal L}b$, so $a=tu$ and $b=vt$ for some $u,v$, giving $t=tuvt$. Stability itself follows from finiteness: if $a\mathrel{\mathcal J}ab$, write $a=pabq$, iterate $a=p^ka(bq)^k$, and choose $k$ so that $p^k$ is idempotent. This gives $p^ka=a$ and hence $a=a(bq)^k\in abM$. The dual argument proves the other direction. The class-size identity is the usual consequence of Green's lemma.

Let $G$ be the unit group, $A=M\setminus(G\cup K)$ and $A_{\rm reg}$ the regular elements in $A$. Set $a=|A_{\rm reg}|$. The supplied one-sided ideals determine the two-sided ideals by $MxM=\bigcup_{y\in Mx}yM$, and thus determine all the Green classes. Units are exactly the elements $x$ with $xM=M$, by finiteness. For $x\notin K$, regularity can be tested in the quotient: a nonzero value equal to the image of $x$ in an equation $xux=x$ lifts uniquely to $x$. For $x\in K$ every product needed for that test is supplied. Thus all the data used below are available in the reduced model.

**Lemma 2 (classical two-factor characterization; cf. [8,9,10]).** An element $t$ is outside $E(M)$ if and only if $xy=t$ for some $x,y\ne t$.

*Proof.* The complement $M\setminus\{t\}$ generates $M$ if and only if it generates $t$. The displayed factorization suffices. Conversely, take a shortest positive word over the complement with value $t$. Its length is at least two and its penultimate prefix has value different from $t$, yielding the desired factorization. $\square$

## 3. The arithmetic reduction

For a $\mathcal J$-class $J$, put $U_J=\{x:J_x>J\}$ and define the local generating family
$$
\mathcal F_J=\{S\subseteq J:J\subseteq\langle U_J\cup S\rangle\}.
$$

**Lemma 3 (local factorization and invariant part).** A subset $S$ generates $M$ exactly when $S\cap J\in\mathcal F_J$ for every $J$. Each local family for a class outside $K$, or for a regular class inside $K$, is determined by the reduced structural data alone.

*Proof.* A word evaluating into $J$ can use only letters of class at least $J$, by ideal monotonicity. This proves necessity. For sufficiency, descend the finite partially ordered set of classes: all elements of $U_J$ have already been generated, and the local condition generates $J$. Consequently the local generating enumerators multiply, and inclusion-minimal global generating sets are exactly unions of inclusion-minimal local choices.

For $J$ outside $K$, any word yielding an element of $J$ has nonzero quotient value, which determines its actual value. Thus the local family is fixed.

For $J\subseteq K$ regular, define the two translations of $x$ on $K$ by $L_x(k)=xk$ and $R_x(k)=kx$. Both are supplied for every label. The pair $\tau(x)=(L_x,R_x)$ is multiplicative when pairs are composed by
$$
(L,R)(L',R')=(L\circ L',R'\circ R).
$$
Therefore both the quotient value and the translations of a word are independent of the compatible table. If $z,e\in K$ have the same translations and $e^2=e$, then $z^2=ze=e^2=e$. For any $t\in J$, choose an idempotent $e\in J$ with $et=t$: if $tut=t$, take $e=tu\in K$, which is idempotent and $\mathcal J$-equivalent to $t$. If $z\in K$ has the translations of $t$, then $ez=et=t$.

Suppose a local subset generates all of $J$ in one compatible table. For each $t\in J$, choose words for $t$ and for such an $e$. In any other table, the words evaluate in $K$ with the same translations. Square the word for $e$, obtaining $e$, and multiply by the word for $t$, obtaining $t$. This proves invariance of the full local family, not invariance of individual word values. $\square$

The following nonregular-class dichotomy is classical: Donoven, Mitchell and Wilson [3, Lemma 3.2, Proposition 3.3 and Corollary 3.4], specializing their generating set to the entire semigroup, give the maximal-subsemigroup criterion for the absence of generation from above. We recall the local counting consequence for clarity, not as a separate novelty claim.

A nonregular class $C$ is called **missing** if $\langle U_C\rangle\cap C=\varnothing$, and **present** otherwise. Any one member of $C$ generates all of $C$ relative to $U_C$: for $c,d\in C$, write $d=pcq$; the multipliers belong to strictly higher classes (or are omitted identities), since no product of two members of $C$ stays in $C$. Consequently a present class imposes no restriction on a local generating subset, whereas a missing class requires a nonempty local subset. Equivalently, presence means there is a **first-entry witness** $xy\in C$ with $J_x,J_y>C$. In a word over $U_C$ with value in $C$, take the first node in a binary multiplication tree having value in $C$; all its descendants have class at least $C$, so its two children lie strictly above $C$.

Let $\mathcal Z$ be the set of missing nonregular classes inside $K$. The ordinary local generating-set enumerator of such a class of size $u$ is $(1+w)^u-1$ when missing, and $(1+w)^u$ when present. Its inclusion-minimal enumerator is $uw$ when missing and $1$ when present. Let $r_*$ be the least degree of the product of the ordinary local enumerators for the fixed part in Lemma 3 and $g_*$ its leading nonzero coefficient. Both are computable without queries by enumerating local subsets, using the signature test described below. Let $E_*$ denote the union of the intersections of the local families of this fixed part. The preceding characterization gives
$$
b=|\mathcal Z|=r-r_*,
\qquad
P=\prod_{C\in\mathcal Z}|C|=g_r/g_*,
\qquad
|E(M)|=|E_*|+\#\{C\in\mathcal Z:|C|=1\}.
\tag{1}
$$
Empty products equal one. Every class whose missing status is fixed can be accounted for in preprocessing; alternatively retain its known contribution in the following calculation.

Let $\Omega(u)$ be the number of prime factors of $u$, counted with multiplicity, with $\Omega(1)=0$. For positive integers $u$,
$$
\mathbf 1_{\{u=1\}}=1-\Omega(u)+\max(0,\Omega(u)-1).
$$
Summing over $\mathcal Z$ yields
$$
m_1=b-\Omega(P)+\sum_{C\in\mathcal Z}\max(0,\Omega(|C|)-1).
\tag{2}
$$
The summand vanishes at one and at every prime size. Thus **knowing the presence statuses of the ambiguous composite-size classes suffices to recover the cardinality of $E(M)$**. Here a class is ambiguous if it is missing in one compatible table and present in another. It is not necessary to identify the individual missing singleton labels. In particular, only classes of size at least four need to be queried for the counting and decision tasks.


**Direct signature test (no table enumeration).** Form the known image of the homomorphism $x\mapsto(q(x),\tau(x))$, where $q$ is the quotient map. There are at most $n$ image elements, and their product is computable from the quotient and composition of translations. For a regular interior class $J$ and $S\subseteq J$, generate the signatures of $U_J\cup S$. The subset $S$ is locally generating exactly when the signature closure contains $(0,\tau(t))$ for every $t\in J$. Indeed for each $t$ choose $e\in J$ idempotent with $et=t$; the word for the signature of $e$ squares to $e$, and the word for the signature of $t$ multiplied on the left by $e$ gives $t$. Exterior classes use the known nonzero quotient labels. Thus the fixed local families can be computed without enumerating compatible tables, although enumerating their subsets can still be exponential.

## 4. Exterior transport and localization

Fix an ambiguous nonregular class $C\subseteq K$. All its first-entry witnesses in any compatible table have both factors in $A$. Indeed, a witness involving $K$ would have a supplied product and contradict missing status in another table. A unit factor cannot take a strictly higher class into $C$. A witness lies strictly above $C$ in each coordinate.

**Lemma 4 (exterior transport).** If $xy=c\in C$ is a first-entry witness in a compatible table, then there are $r,l\in C$ with $xr=c=ly$ in every compatible table. If $pc\in C$, then $px\in A$ and $(px)y=pc$. Dually, $cq\in C$ implies $yq\in A$ and $x(yq)=cq$. Every $d\in C$ is a first-entry output in every table in which $C$ is present.

*Proof.* In a table where $C$ is missing, the fixed labelled right ideal $xM$ contains $c$, so $xr=c$ there. By ideal monotonicity $J_r\ge C$. Strict inequality would contradict missing status, so $r\in C\subseteq K$, making the product known. The argument for $l$ is dual.

Now let $pc\in C$. The product $(px)y=pc$ implies $J_{px}\ge C$. If $px\in K$ and $J_{px}>C$, the product $(px)y$ is supplied and would be a first-entry witness in the missing table (the class order is fixed). If $px\in C$, the equality $(px)r=pc\in C$ contradicts nonregularity. Thus $px\notin K$, and it is not a unit because $x$ is not a unit. The dual proof applies on the right. For arbitrary $d\in C$ write $d=pcq$. By ideal monotonicity both $pc,cq\in C$, and $(px)(yq)=d$ with both factors in $A$. They are strictly above $C$ because they are exterior and their product lies in $C$. $\square$

For a specified member $c\in C$ define the stabilizers
$$
P_c=\{u:uc=c\},\qquad Q_c=\{v:cv=c\}.
$$
These are fixed submonoids. They avoid $K$ by Lemma 4: a multiplier from $K$ stabilizing $c$ would put the transported exterior coordinate in $K$. All their internal products are supplied by the nonzero quotient values.

For each witness $xy=c$, take $r,l$ as in Lemma 4. Since $xr=c$ and $r\mathrel{\mathcal J}c$, stability gives $r\mathrel{\mathcal L}c$. Hence there exists $u$ with $uc=r$, so $xu\in P_c$ is a nonunit. Dually $l\mathrel{\mathcal R}c$ gives $v$ with $cv=l$, so $vy\in Q_c$ is a nonunit. Therefore both stabilizers contain nonunits.

Choose a nonunit idempotent $e\in P_c$ whose ambient $\mathcal J$-class is minimal among the nonunit members of $P_c$. Such a choice exists: take a member of a minimal class and an idempotent positive power of it, which remains in the submonoid and cannot drop to a strictly lower class. Choose $f\in Q_c$ dually. These choices are made from supplied data; minimality does not assert the existence of a least class.

**Lemma 5 (regular localization and size domination).** In every compatible table, $C$ is present if and only if some $x\in\mathcal R(e)$ and $y\in\mathcal L(f)$ satisfy $xy=c$. These Green classes are subsets of $A_{\rm reg}$. Moreover, for every such localized witness,
$$
|\mathcal L(x)|\ge|\mathcal L(c)|,\qquad
|\mathcal R(y)|\ge|\mathcal R(c)|,
\tag{3}
$$
so $|\mathcal L(x)|\,|\mathcal R(y)|\ge|C|$.

*Proof.* If $C$ is present, Lemma 4 supplies a witness $xy=c$. With $u,v$ as above, $exu\in P_c$ is nonunit, because $(exu)c=ec=c$. The inequalities $J_{exu}\le J_{ex}\le J_e$ and minimality imply equality throughout. Stability applied to $ex$ gives $ex\mathrel{\mathcal R}e$. Similarly $yf\mathrel{\mathcal L}f$. Then $(ex)(yf)=ecf=c$. The classes of exterior idempotents consist of regular exterior nonunits, so the reverse implication holds.

For a localized witness $xy=c$, take $u$ as above. For each $d\in\mathcal L(c)$ choose $p,q$ with $pc=d$ and $qd=c$. Then $(qpxu)c=c$, so $qpxu$ is a nonunit of $P_c$. Since
$$
J_{qpxu}\le J_{px}\le J_x=J_e,
$$
minimality implies $px\mathrel{\mathcal J}x$, and stability gives $px\mathrel{\mathcal L}x$. The chosen elements $px$ are distinct for distinct $d$ because $(px)y=d$. This gives an injection of $\mathcal L(c)$ into $\mathcal L(x)$. The dual argument gives the second inequality. The class-size identity in Section 2 gives their product at least $|C|\,|\mathcal H(c)|\ge|C|$. $\square$

### Direct stabilizer surjections (alternative proof of size domination)

For any element $c$ of a finite monoid, choose idempotents $e,f$ in the least ambient J-classes of the left and right point stabilizers, respectively. The maps $x\mapsto xc$ from $\mathcal L(e)$ to $\mathcal L(c)$ and $y\mapsto cy$ from $\mathcal R(f)$ to $\mathcal R(c)$ are onto. For the first, $x\mathrel{\mathcal L}e$ implies $x=pe,e=qx$, so $xc=pc,c=qxc$. Conversely if $d\mathrel{\mathcal L}c$, choose $p,q$ with $pc=d,qd=c$. Since $qpe$ stabilizes $c$, minimality gives $J_e\le J_{qpe}\le J_{pe}\le J_e$. Stability yields $pe\mathrel{\mathcal L}e$ and $(pe)c=d$. The second map is dual. In addition $(x,y)\mapsto xcy$ maps $\mathcal L(e)\times\mathcal R(f)$ onto $\mathcal J(c)$: if $kx=e,yh=f$, then $k(xcy)h=c$; for $d=pcq\mathrel{\mathcal J}c$, stability gives $pc\mathrel{\mathcal L}c,cq\mathrel{\mathcal R}c$, so choose $xc=pc,cy=cq$ and obtain $xcy=d$. Hence $|\mathcal L(e)||\mathcal R(f)|\ge|\mathcal L(c)||\mathcal R(c)|\ge|\mathcal J(c)|$. This proves the size inequalities in Lemma 5 and the direct algorithm without invoking a presence witness or the ideal-inference pretest in this step. The other steps of localization are unchanged. For $c\in K$, these maps use only supplied K-factor products. Pin [13, manuscript 15 April 2026, Theorems 2.5, 2.7, 3.9 and Corollary 3.10] gives closely related qualitative control through regular classes and stabilizers. Hall–Munn [20, Theorem 2.1 and Corollary 2.2] establishes classical quantitative domination of H-classes by subgroups under a minimality hypothesis. East–Higgins [21, Theorems 1–2] records the classical finite D=J and inheritance results. No historical novelty is claimed for this elementary surjection lemma. See the [comparison and evidence correction](../reviews/P03-Pin-2026-full-text-surjective-stabilizers-2026-11-24.md) and [executed audit](../experiments/stabilizer-surjective-green-maps-audit.js).

## 5. The weighted graph bound

**Lemma 6 (three-region inequality).** Let $X,Y,Z$ be disjoint finite sets of vertices with nonnegative masses $N_i$ and positive dimensions $l_i,r_i$. Assume $N_i\le l_ir_i$ for $i\in Z$. Let $\mathcal E$ be a set of directed edges contained in
$$
(X\times Y)\cup(X\times Z)\cup(Z\times Y).
$$
For every edge $i\to j$ require $l_i r_j\ge s>0$. Then
$$
\sum_{i\to j\in\mathcal E}\frac{N_iN_j}{l_i r_j}
\le \frac{\left(\sum_iN_i+s|\mathcal E|\right)^2}{4s}.
\tag{4}
$$

*Proof.* Fix edges and dimensions. The expression on the left is linear in the masses on $X$ when other masses are held fixed. Concentrate the entire $X$ mass $U$ at a vertex $x$ of maximum linear coefficient. Then concentrate the entire $Y$ mass $V$ at a vertex $y$ in the same way with the new $X$ masses fixed. These changes do not decrease the expression. They are numerical relaxations, not changes to an algebraic structure. Masses in $Z$ are unchanged. If either group is empty, its mass is zero.

If the edge $x\to y$ is absent, the remaining expression is bounded by $(U+V)\sum_{i\in Z}N_i/s$, which is at most $(\sum_iN_i)^2/(4s)$.

Otherwise put $\lambda=l_x$ and $\rho=r_y$, so $\lambda\rho\ge s$. A vertex in $Z$ incident to just one of $x\to i$ or $i\to y$ contributes at most $N_i\max(U,V)/s$. For a vertex incident to both, write its parameters as $N,l,r$. The inequalities $\lambda r\ge s$ and $l\rho\ge s$ give
$$
(l-s/\rho)(r-s/\lambda)\ge0,
$$
hence $s(l/\lambda+r/\rho)\le lr+s^2/(\lambda\rho)\le lr+s$. Multiplying by $N/(lr)$ and using $N\le lr$ yields
$$
\frac{sN}{\lambda r}+\frac{sN}{l\rho}\le N+s.
$$
Its combined contribution is therefore at most $(N+s)\max(U,V)/s$. Assign $s$ additional units of mass to each such doubly incident vertex. Their number is at most $|\mathcal E|$, since their incoming edges are distinct. Let $W$ denote the sum of the masses of incident $Z$ vertices with these additions. Then $U+V+W\le\sum_i N_i+s|\mathcal E|$ and the concentrated expression is at most
$$
\frac{UV+W\max(U,V)}s
=\frac{\max(U,V)(\min(U,V)+W)}s
\le\frac{(U+V+W)^2}{4s}.
$$
This proves (4). $\square$

**Theorem 7 (size-restricted class recovery).** Under the reduced structural data, without requiring generating statistics, the presence statuses of any selected $d$ ambiguous nonregular interior classes of size at least $s$ can be recovered nonadaptively using at most
$$
\frac{(a+sd)^2}{4s}+dB^2+\frac{2a^2}{B}
\tag{5}
$$
queries, for every integer $B\ge2$, where $a=|A_{\rm reg}|$ and $s\ge1$ is an integer.

*Proof.* Choose one member $c$ of each selected class and its fixed rectangle $\mathcal R(e)\times\mathcal L(f)$ from Lemma 5. Retain only cells that report $c$ in some compatible table. This is permitted by free computation, and guarantees the size inequality (3) on all retained cells. The output $\mathcal J$-class is constant on each Cartesian product $\mathcal L(x)\times\mathcal R(y)$ in any table: mutual left divisibility of the first coordinates, and mutual right divisibility of the second coordinates, imply mutual two-sided divisibility of the products. Thus one query per distinct such class pair suffices, taking the union across all selected rectangles. A response in $C$ anywhere in a retained pair is a genuine first-entry witness. Conversely the localization ensures some retained pair reports $C$ if $C$ is present. All representatives can be fixed in advance.

First pay at most $dB^2$ for rectangles with both side sizes smaller than $B$. Next pay at most $2a^2/B$ for pairs whose first $\mathcal L$-class or second $\mathcal R$-class has size at least $B$. Indeed there are at most $a/B$ classes of each large type, each paired with at most $a$ classes of the other kind. Counts may overestimate the union, which is harmless.

The remaining pairs have first $\mathcal L$-size and second $\mathcal R$-size below $B$, with either first $\mathcal R$-size or second $\mathcal L$-size at least $B$. Partition the relevant regular exterior $\mathcal J$-classes into three groups:
- $X$: $\mathcal R$-size at least $B$, $\mathcal L$-size below $B$;
- $Y$: $\mathcal L$-size at least $B$, $\mathcal R$-size below $B$;
- $Z$: both sizes below $B$.

Both-large classes cannot occur in the remaining pairs. For an individual class $J_i$ write $N_i=|J_i|$, $l_i=|\mathcal L(x)|$, $r_i=|\mathcal R(x)|$ for $x\in J_i$. Then $N_i\le l_i r_i$. Form an edge $i\to j$ if some remaining pair belongs to $J_i\times J_j$. Edges lie in the three regions of Lemma 6, and $l_i r_j\ge s$ by (3). The number of class pairs in each edge region is at most $(N_i/l_i)(N_j/r_j)$. Crucially, each selected target contributes at most one edge: its chosen rectangle belongs to a single ordered pair of ambient $\mathcal J$-classes. Thus $|\mathcal E|\le d$, irrespective of overlaps among target supports.

Lemma 6 with $\sum_i N_i\le a$ bounds the number of remaining pairs by $(a+sd)^2/(4s)$. Adding the two initial costs proves (5). $\square$

Since $sd\le|K|$, the selected classes being disjoint subsets of $K$, we have $a+sd\le n$. For fixed $s$, choosing $B=\max(2,\lceil n^{1/3}\rceil)$ gives the uniform bound
$$
D_s\le \frac{n^2}{4s}+O(n^{5/3}).
\tag{6}
$$
Applying (6) at $s=4$ to the ambiguous composite-size classes and then using (1)–(2) proves the nonadaptive upper bound for counting and hence for decision in Theorem 1. If no such classes are ambiguous, no queries are needed. The upper bound is informational, not a claim of polynomial-time preprocessing.

### A direct metadata-only implementation of the selected-class bound

The proof of Theorem 7 used compatible-table enumeration to decide ambiguity and retain potentially witnessing cells. Neither is necessary. The following alternative works for any selected nonregular classes, not necessarily known to be ambiguous, using only supplied data.

First, for $C\subseteq K$ declare presence if any pair strictly above $C$ with a factor in $K$ has its known product in $C$. Also declare presence if for some $t\in C$ and $x$ strictly above $C$, $t\in xM$ but no $r\in C$ satisfies $xr=t$; or dually $t\in My$ but no $l\in C$ satisfies $ly=t$. Indeed the principal ideal guarantees a factor and ideal monotonicity forces that factor to lie strictly above $C$ when equality is excluded. These tests use only known products. If neither test succeeds, every possible first-entry witness has exterior nonunit coordinates, and the equalities $xr=t=ly$ with $r,l\in C$ used in Lemma 4 follow from the second test's failure, without any missing compatible table. The transport proof is unchanged: a transported coordinate in $K$ would either supply a known first-entry witness (excluded by the first test) or produce a product of two members of a nonregular class within that class (impossible).

Fix $c\in C$. If either stabilizer $P_c,Q_c$ intersects $K$ or lacks a nonunit, declare absence, because the proof of Lemma 5's stabilizer existence (using the preceding transport) would otherwise contradict that condition. Else choose the minimal-class idempotents $e,f$ exactly as in Lemma 5. Retain every pair $x\in\mathcal R(e),y\in\mathcal L(f)$ satisfying $c\in xM\cap My$. A present class has a localized witness in this rectangle, and each representative response in $C$ is a first-entry witness. To see the size domination for **all retained pairs**, take $r\in C$ with $xr=c$ by failure of the second test. Write $r=uc$ using stability. For $d\in\mathcal L(c)$ take $p,q$ with $pc=d$ and $qd=c$. Then $qpxu$ lies in the nonunit stabilizer, so minimality and stability give $px\mathrel{\mathcal L}x$. The injection now follows from $(px)r=d$ rather than $(px)y=d$. The dual proves the other size bound. Thus (3) holds for every retained pair without testing whether any compatible table actually has $xy=c$. Query the same one-representative-per-$\mathcal L\times\mathcal R$-pair union as in Theorem 7. All the counting in (5) applies unchanged, with $d$ counting the selected classes. In particular select all composite-size nonregular interior classes, apply (2), and obtain the same coefficient $1/16$.

This variant makes query planning polynomial in explicit structural data by bounded loops over labelled elements and classes. Combined with the direct signature test in Section 3, the upper algorithm no longer requires enumeration of compatible tables at any stage. This does not assert polynomial-time computation of generating-set counts. See the [proof and source comparison](../reviews/P03-ideal-extensions-metadata-only-localization-2026-11-24.md) and [executed audit](../experiments/metadata-only-localization-audit.js).

**Canonical class-pair plan.** The least ambient J-class met by a finite stabilizer submonoid is unique: the product of all its elements lies below each in ambient J-order, and an idempotent power remains in that least class. In the surviving case of the direct algorithm these classes are regular exterior nonunit classes. For $x\mathrel{\mathcal R}e$ and $y\mathrel{\mathcal L}f$, the conditions $c\in xM$ and $c\in My$ are automatic, since $ec=c=cf$. Finite Green incidence implies that the rectangle represents every L-class of $J_e$ paired with every R-class of $J_f$. Thus, with one edge for each distinct ordered endpoint class pair $(i,j)$, the unpruned number of representatives is exactly $\sum_{(i,j)}N_iN_j/(l_ir_j)$, with no dependence on the chosen idempotents in those least classes. Supplied products can be skipped. This is the cost of the specified plan, not an instance-optimality theorem. The existing weighted estimate still applies. See the [kernel and relative-generation comparison](../reviews/P03-stabilizer-kernels-relative-generation-2026-11-24.md) for a proof of the kernel observation, targeted literature reads, and executed audit.

### Additional statistics: upper bounds beyond the sharp L=0 model

Suppose the supplied statistics also include $g_{r+j}$ for $1\le j\le L$. This is a different (stronger) statistical input model; denote its decision/count costs by $D_L(n)$. If $F(w)=w^{r_*}(g_*+g_*'w+\cdots)$ is the fixed ordinary local factor, and $D$ is the total size of nonregular interior classes, write $p_1=\sum_{C\in\mathcal Z}|C|$. The coefficient ratio in
\[
G(w)=F(w)(1+w)^{D-p_1}\prod_{C\in\mathcal Z}((1+w)^{|C|}-1)
\]
is $g_{r+1}/g_r=g_*'/g_*+D-(p_1+b)/2$. Thus $p_1$ is known when $L\ge1$. Use the classical completely additive function $A(s)=\sum_p p\,v_p(s)$ (Alladi–Erdős [15]), with $A(1)=0$. For $s>1$, $s-A(s)$ vanishes exactly on primes and 4, and is positive otherwise. Consequently
\[
m_1=p_1-A(P)-\sum_{\substack{C\in\mathcal Z\\ |C|\ge6,\ |C|\text{ composite}}}(|C|-A(|C|)).
\]
Theorem 7 applied with $s=6$ gives $D_1(n)\le n^2/24+O(n^{5/3})$ for exact deterministic decision and cardinality, adaptive or nonadaptive. This is an upper bound, not a matching theorem.

More generally the previously established moment equivalence (proved in the [linked note](../reviews/P03-joint-statistics-constraints-2026-11-24.md)) recovers $b,P$ and the power sums with exponents $j=1$ or positive even $j\le L$. Define $s_L$ as the least maximum part of two positive-integer multisets having these same statistics but different multiplicity of 1. Equivalently it is the first $k$ where the count, prime-valuation and moment matrix on $1,\ldots,k$ has a rational kernel vector with nonzero first entry. Query classes of size at least $s_L$ and subtract their statistics; the remaining singleton multiplicity is determined by that matrix's row space. Therefore $D_L(n)\le n^2/(4s_L)+O_L(n^{5/3})$. Exact computations give $s_L=4,6,8,8,9,9,10,10,12,12,14,14,15$ for $L=0,\ldots,12$. A Vandermonde argument on the even moments gives $s_L\ge\lfloor L/2\rfloor+2$; in particular $D_{L(n)}(n)=o(n^2)$ for $L(n)\to\infty$, by monotonicity and the fixed-$L$ bounds. The minimum maximum part is not the minimum divisor modulus used in the matching lower-bound scheme. Matching coefficients for cardinality at all fixed levels, and for decision at L<=3, are established in Sections 8–9.

Compulsory generating blocks have classical precedents (Berman [16], Proposition 3.5), as do sum/product/length collisions (Cha et al. [17], citing Kelly) and inference from generating statistics (Lucchini [18], Section 3). The [arithmetic threshold report](../reviews/P03-arithmetic-statistical-thresholds-2026-11-24.md) gives the complete proof, source scope, and [executed exact audit](../experiments/statistical-threshold-arithmetic-audit.js).

## 6. Matching construction

Let $p,q$ be positive integers. Let $G=\mathbb Z/4\mathbb Z$ be a group of units (its identity is the group label $0_G$). Use a disjoint carrier consisting of $G$, two rectangular bands
$$
A_0=\{a_{c,i}:c\in\mathbb Z/2,\ 1\le i\le p\},\quad
B_0=\{b_{j,d}:1\le j\le q,\ d\in\mathbb Z/2\},
$$
and target layers $T_\ell=\{t_{\ell,c,d}:c\in\mathbb Z/u_\ell,\ d\in\mathbb Z/v_\ell\}$, with $(u_\ell,v_\ell)$ respectively
$$
(1,1),\ (2,2),\ (2,1),\ (1,2)
\quad(\ell=0,1,2,3).
$$
Include an absorbing zero $z$ distinct from $0_G$ and set $K=\bigcup_\ell T_\ell\cup\{z\}$. All products within $K$ are $z$. Let $W$ be a $p\times q$ array with entries in $\{-1,0,1,2,3\}$; $-1$ denotes the absorbing-zero label.

Besides the group law, define nonunit products by
$$
\begin{aligned}
a_{c,i}a_{c',i'}&=a_{c,i'},\\
b_{j,d}b_{j',d'}&=b_{j,d'},\\
a_{c,i}b_{j,d}&=
\begin{cases}z&W_{ij}=-1,\\
t_{\ell,c\bmod u_\ell,d\bmod v_\ell}&W_{ij}=\ell,
\end{cases}\\
a_{c,i}t_{\ell,c',d'}&=t_{\ell,c\bmod u_\ell,d'},\\
t_{\ell,c',d'}b_{j,d}&=t_{\ell,c',d\bmod v_\ell}.
\end{aligned}
\tag{7}
$$
All unlisted nonunit products are $z$. A group element $g$ acts on the left by adding $g$ modulo the relevant modulus to the first cyclic coordinate of $A_0$ and the targets, and acts trivially on $B_0$. On the right it adds $g$ to the last cyclic coordinate of $B_0$ and the targets, and acts trivially on $A_0$. Both actions fix $z$.

**Lemma 8 (associativity and common data).** Every label array gives a monoid, and all such monoids have the same reduced structural data and the same proper principal-ideal internal tables.

*Proof.* Write $T=\bigcup T_\ell$. For nonunit triples, the only type strings capable of a nonzero output under either bracketing are $AAA,BBB,AAB,ABB,AAT,ATB,TBB$, where $A,B$ denote $A_0,B_0$. The first two are rectangular band laws. For $AAB$ both bracketings use the array position from the second $A$ column and the $B$ row, with target coordinates from the first $A$ and $B$. For $ABB$ the position uses the $A$ column and first $B$ row, with target coordinates from $A$ and last $B$. For $AAT,TBB$ the same target coordinate is overwritten by either bracketing. For $ATB$ the two independent target coordinates are overwritten in either order. All other strings evaluate to $z$ in both bracketings; triples containing $z$ also do.

Group actions are commuting left and right actions because all moduli divide four. For one group factor, the identities $(gx)y=g(xy)$, $(xg)y=x(gy)$ and $(xy)g=x(yg)$ follow from (7): an outer shift acts on the corresponding surviving coordinate, while a middle shift either is trivial on both sides or is applied to a discarded coordinate. A zero output is preserved. The group law and action identities cover all remaining triples. The group identity acts identically on all labels. Thus the operation is associative and unital.

The principal right ideal of $a_{c,i}$ consists of its $A_0$ row, all targets with first coordinate $c\bmod u_\ell$ in each layer, and $z$. Its left ideal consists of its $A_0$ column and $z$. The principal left ideal of $b_{j,d}$ consists of its $B_0$ column, all targets with last coordinate $d\bmod v_\ell$ in each layer, and $z$; its right ideal consists of its $B_0$ row and $z$. A target's left ideal consists of the members of its own layer with its last coordinate fixed, and $z$; its right ideal fixes its first coordinate instead. These descriptions follow from the fixed target products, irrespective of whether a layer occurs in $W$. The two-sided ideals of $A_0,B_0$ are respectively $A_0\cup K,B_0\cup K$, those of targets are $T_\ell\cup\{z\}$, and that of $z$ is $\{z\}$. Unit ideals are the entire monoid. Every potentially varying cell belongs to $A_0\times B_0$, and no proper principal ideal contains both factors. The quotient, all products involving $K$, unit actions and labelled ideals are therefore fixed. The bands, units and $z$ are regular; all nonzero targets are nonregular because $T_\ell M T_\ell=\{z\}$. $\square$

**Lemma 9 (balanced promises).** Assume $pq\ge2$. Restrict the arrays to two cases: either exactly the labels $0,1$ occur among nonnegative entries, both at least once, or exactly the labels $2,3$ occur, both at least once. All arrays in the two cases have
$$
n=2(p+q)+14,\quad r=p+q+3,\quad
H_M(w)=2^{p+q+3}w^{p+q+3}.
\tag{8}
$$
The first case has $E(M)=\varnothing$; the second has $E(M)=T_0$.

*Proof.* A generating subset must generate the unit group, meet every column of $A_0$, every row of $B_0$, and every target layer absent from $W$. No nonunit product can yield a unit, and the complement of each indicated exterior block or absent layer is closed under products. Conversely a generator of the cyclic unit group and one member from each required block produce the whole block by unit actions. The array then produces each present target layer, and left and right unit actions generate all its members; a chosen member generates each absent layer by the same actions. The zero is generated by $B_0A_0$. Generation of $G$ requires one of its two generators of order four, even under the positive-word convention. These conditions characterize all inclusion-minimal sets: exactly one such generator, exactly one representative per exterior block, exactly one per absent target layer, and no extra labels. The two absent-layer size lists are $(2,2)$ and $(1,4)$, both with count two and product four. This yields (8), and $g_r=h_r$. The intersection of the inclusion-minimal sets is empty except for the member of the absent singleton in the second case. $\square$

**Lemma 10 (exact promised query cost).** The deterministic adaptive and nonadaptive emptiness and counting costs on this promise equal $pq-1$.

*Proof.* Each query is either fixed or reads exactly one array position, with the label recoverable from the returned element. If a transcript reveals absorbing-zero labels at at most $pq-2$ distinct positions, it is compatible with both cases by placing the two required labels in two unqueried positions. A deterministic procedure cannot terminate there. This lower bound applies also with the stronger side data, by Lemmas 8–9. Conversely query any $pq-1$ positions: at least one nonnegative label must occur, revealing the case. Its value also determines $|E|$ on the promise. $\square$

## 7. All orders and conclusion

For even $n$ choose $p+q=(n-14)/2$ and $p,q$ differing by at most one. Then $pq=\lfloor(n-14)^2/16\rfloor$. For odd $n$ add one extra singleton layer $T_*$ with the same fixed actions as $T_0$, and fix one designated array position to its label in both cases. Use the same two promises on all other positions. Lemma 8 remains valid by the same multiplication rules; the extra singleton is always present, so does not change either the required generator choices or $E$. The missing size lists remain $(2,2)$ and $(1,4)$. Now $n=2(p+q)+15$, there are $pq-1$ free positions, and their exact promised decision cost is $pq-2$ by the proof of Lemma 10. With $p,q$ balanced, the lower bound in Theorem 1 follows for every $n\ge23$.

For each task the lower bound is $n^2/16-O(n)$; the nonadaptive upper bound in (6) at $s=4$ is $n^2/16+O(n^{5/3})$. Counting is at least as difficult as deciding emptiness, and nonadaptive algorithms are no more powerful than adaptive ones. The bounds therefore squeeze all four costs in both side-data models to
$$
\lim_{n\to\infty}D(n)/n^2=1/16.
$$
This proves Theorem 1.

The argument also yields the restricted upper coefficient $1/(4s)$ when only ambiguous composite classes of size at least $s$ need to be tested, for example $1/24$ when there are no ambiguous classes of size four. No matching lower bound for such restrictions is asserted here. Further work includes less generous side data, finite-order bounds, randomized complexity, stronger generating-set statistics, and labelled recovery of $E$.

## 8. Sharp coefficients with additional generating statistics

**Theorem 11 (three further sharp limits).** In the model $D_L$ of Section 5, for either structural side-data model, and for each of deterministic exact decision and cardinality, adaptive or nonadaptive,
\[
\lim_{n\to\infty}D_1(n)/n^2=1/24,\qquad
\lim_{n\to\infty}D_2(n)/n^2=\lim_{n\to\infty}D_3(n)/n^2=1/32.
\]
The lower bounds also hold with the entire inclusion-minimal generating-set size enumerator supplied.

*Proof.* The upper bounds follow from Section 5 and the certified thresholds $s_1=6$, $s_2=s_3=8$. For the lower bounds use the multiplication rules (7) with $A=[U]\times[p]$, $B=[q]\times[V]$, arbitrary layer dimensions $u_\ell\le U,v_\ell\le V$, and arbitrary surjections $\alpha_\ell:[U]\to[u_\ell]$, $\beta_\ell:[V]\to[v_\ell]$ replacing the two modular-coordinate maps. Replace the unit group by $C_3$ acting trivially on all nonunits on both sides. The seven nonzero nonunit type strings in Lemma 8 have the same outputs in both bracketings, with the surjections simply replacing coordinate reduction. Triples involving units associate by the trivial actions and group law. Surjectivity suffices for the principal ideal descriptions in Lemma 8, with coordinates replaced by their images. Thus all structural data remain fixed for every $W$, including every proper principal-ideal internal table.

Generation now requires a generating subset of $C_3$, full row and column coverage of each band, and one member of every absent target layer. Necessity follows from the multiplication types and surviving row/column coordinates; sufficiency follows from the rectangular band law, surjectivity of the two fixed layer actions, and the fact that each present layer is generated by one occupied array position. The zero is generated by a $BA$ product. For $p\ge U\ge2$, $q\ge V\ge2$, the exterior rank is $1+p+q$. The leading exterior count is twice the product of the numbers of surjections $[p]\to[U]$ and $[q]\to[V]$. In particular the old unit-action counting formula is not used here. Let $F$ and $H_{\rm fix}$ be the common exterior ordinary and inclusion-minimal enumerators. If $Z$ is the set of absent layers, with sizes $s_\ell$, $D=|K|$, $b=|Z|$, $P=\prod_{\ell\in Z}s_\ell$, $p_j=\sum_{\ell\in Z}s_\ell^j$, then
\[
G_M(w)=F(w)(1+w)^{D-p_1}\prod_{\ell\in Z}((1+w)^{s_\ell}-1),\qquad
H_M(w)=H_{\rm fix}(w)Pw^b.
\]
Every band cell can be omitted while preserving row and column coverage, and every unit can be omitted from a generating set of $C_3$. Hence $E$ is exactly the union of absent singleton layers. Two disjoint lists of labelled target layers with equal $b,P$ and required moments give opposite-verdict promises when one absent list contains singletons and the other does not. Require every label of the complementary present list to occur at least once. With $m$ free positions an all-zero transcript on at most $m-b$ positions admits both completions, so the exact promised cost is $m-b+1$; querying that many positions also suffices.

For $L=1$, take $U=2,V=3$ and the two lists $(1,3,4,4)$, $(2,2,2,6)$. They have $b=4,p_1=12,P=48$ and every size has a feasible rectangular shape, including size four despite its not dividing six. The order is $n=2p+3q+28$. For all sufficiently large $n$, choose $q$ of the same parity as $n-28$ within bounded distance of $(n-28)/6$, and $p=(n-28-3q)/2$. Then $pq=(n-28)^2/24-O(1)$ and the lower cost is $pq-3$.

For $L=2,3$, take $U=2,V=4$, lists $(1,3,3,3,4,4,8)$ and $(2,2,2,2,6,6,6)$. They have $b=7,p_1=26,P=3456,p_2=124$; every size is feasible. Equal moments imply equal coefficients through $g_{r+3}$ by the earlier moment identity (the normalized logarithm has no cubic term). The order is $n=2p+4q+56+\delta$, $\delta=n\bmod2$, with one fixed-present singleton layer and one reserved position if $\delta=1$. Choose $q$ within bounded distance of $(n-56-\delta)/8$, $p=(n-56-\delta-4q)/2$. Then $pq=(n-56-\delta)^2/32-O(1)$ and the lower cost is $pq-\delta-6$. Thus the lower bounds hold at all sufficiently large orders and match the upper coefficients in all four deterministic tasks. $\square$

More generally let $a_L$ be the least rectangle area $UV$, $U,V\ge2$, supporting a singleton-changing arithmetic collision on sizes $\{uv:1\le u\le U,1\le v\le V\}$. The same proof with at most $\gcd(U,V)-1$ fixed-present singleton padding layers gives $D_L(n)\ge n^2/(4a_L)-O_L(n)$ for all sufficiently large $n$. Exact arithmetic gives $a_L=4,6,8,8,10,10,12,12,14,14,15,15,18$ for $L=0,\ldots,12$. These are optimal areas for this particular construction, not universal optimum coefficients. In particular $a_L=s_L$ for $L\le3$, whereas the later cases in the scan have $a_L>s_L$ and their universal decision coefficients remain open; Section 9 settles cardinality. The [full proof and source comparison](../reviews/P03-sharp-extra-statistics-non-equivariant-bands-2026-11-24.md) and two executed audits provide details. Rectangular-band rank is classical; see Cherubini, Howie and Piochi [19, Theorem 5.1]. No novelty claim is made for that rank formula.

## 9. A sharp cardinality limit at every fixed statistical level

Write $C_L(n)$ for the worst-case cost of exact cardinality, distinguishing it from emptiness decision $D_L(n)$. The upper bound in Section 5 applies to both. The lower proof below does not apply to emptiness.

**Theorem 12 (sharp cardinality for all fixed levels).** For every fixed nonnegative integer $L$, in either side-data model, for adaptive as well as nonadaptive deterministic algorithms,
\[
\lim_{n\to\infty}C_L(n)/n^2=1/(4s_L).
\]
The same conclusion holds if the full inclusion-minimal generating-set size enumerator is also supplied.

*Proof.* Set $V=s_L$, $U=1$. By definition of $s_L$ choose a singleton-changing arithmetic collision on sizes $1,\ldots,V$. Equivalently take an integer kernel vector with positive first coordinate and split its positive and negative parts into disjoint size multisets of common length $b$, product $P$ and prescribed moments. One list has $d>0$ ones and the other none. Such a vector exists for each fixed $L$ by the polynomial construction in the arithmetic note. Use the construction of Section 8 with this $U,V$, a separate labelled layer of shape $1\times s$ for each part, and the same trivial unit actions. The associativity and common-data proofs of Section 8 hold without change for $U=1$. A generating subset now necessarily contains every member of the right-zero band $A$: a product yielding such a member either has that member as its right $A$ argument or multiplies it by a unit acting trivially. The full generation criterion of Section 8 remains valid (row/column coverage of $A$ now means all of $A$). Its fixed enumerators have a factor $w^p$; the same absent-layer formulas apply. In particular the two complementary label promises have common $r$, prescribed ordinary coefficients and $H$.

For $p\ge2$, $q\ge V\ge2$, every member of $B$, every unit, and the zero can be omitted from some generating subset. Hence $E$ consists of all $p$ members of $A$ together with the absent singleton targets. The two promises have cardinalities $p$ and $p+d$, and both have nonempty $E$. The same zero-transcript argument gives the exact promised cardinality cost $pq-b+1$. Let $c=|K|+3$; then $n=p+Vq+c$. For every sufficiently large $n$, choose $q=\lfloor(n-c)/(2V)\rfloor$ and $p=n-c-Vq$. This requires no padding, and $pq=(n-c)^2/(4V)-O_L(1)$. Thus $C_L(n)\ge n^2/(4s_L)-O_L(n)$ at all sufficiently large orders. Together with the upper bound in Section 5 this proves the limit. $\square$

For example, $L=4,5$ has $s_L=9$ and signed size coefficients $(5,-26,36,-8,0,-18,0,20,-9)$ on $1,\ldots,9$. The two lists have $b=61$, $P=2^{60}3^{36}$, $p_1=273,p_2=1609,p_4=84841$. The one-row construction has order $p+9q+550$ and counts $p$ versus $p+5$. Thus the sharp cardinality coefficient is $1/36$, whereas decision still lies between $1/40$ and $1/36$. This is a distinction in currently proved sharpness results, not a proof that decision is strictly easier in worst-case asymptotics.

An optional instance-dependent query plan for $L=4,5$ is to determine missing counts of sizes at least 10, then choose the cheapest of the six size groups $2,3,4,6,8,9$. Indeed the arithmetic matrix on sizes $1,\ldots,9$ has rank 8 with kernel spanned by the above vector, so fixing any coordinate in those six groups fixes the singleton coordinate. Minimize the union of canonical blocks for the chosen size and the larger sizes, using the known data. This does not establish a smaller universal coefficient for decision. See the [proof and audit report](../reviews/P03-sharp-cardinality-all-statistical-levels-2026-11-24.md) and [one-row construction audit](../experiments/one-row-counting-sharpness-audit.js). This section uses fixed $L$; no uniform lower bound for growing $L(n)$ or randomized sharpness is asserted.

## 10. Decision at L=4,5: the degenerate-block obstruction

For $L=4,5$, the alternative size-coordinate inference in Section 9 permits two sufficient plans: query sizes at least ten and size eight, or query sizes at least ten and size nine. When the fixed indispensable contribution is nonempty, decide immediately; otherwise use the E-free exterior property. For each distinct canonical endpoint pair write $d_{ij}=l_i r_j$, $b_{ij}=N_iN_j/d_{ij}$. The average of the two plan costs charges a block once if it occurs in both, and half if it occurs in just one. Each used block has $d_{ij}\ge8$. A common block with $d_{ij}<10$ must serve both sizes eight and nine, so $d_{ij}=9$. Dimensions $(3,3)$ cannot dominate a size-eight target: its L- and R-class sizes would each be at most three with product eight times its H-size. Thus only common blocks of dimensions $(1,9)$ or $(9,1)$ can obstruct the target averaged rate $1/10$ per endpoint mass product.

For completeness, the weighted variant of Lemma 6 needed here is
\[
\sum_{i\to j\in F}w_{ij}N_iN_j/(l_i r_j)\le(\sum N_i+8|F|)^2/40,
\]
under the same three-region and Z-mass hypotheses, with $l_i r_j\ge8$, $0\le w_{ij}\le1$ and $10w_{ij}\le l_i r_j$. In the concentration proof, if the central edge is absent use the bound $(U+V)\sum_Z N_i/10$. Otherwise put $\lambda=l_x,\rho=r_y$ as before. For a doubly incident Z vertex set $a=10w_{xz}, b=10w_{zy}$. Then $(l-b/\rho)(r-a/\lambda)\ge0$ gives $aN/(\lambda r)+bN/(l\rho)\le N+ab/(\lambda\rho)\le N+16$. Charge eight to each distinct incident edge, so total surcharge is at most $8|F|$. The remainder of the proof is the same quadratic inequality with denominator ten. Apply the small-rectangle and large-class exclusions of Theorem 7 to the union of the two plans; these cost $O(n^{5/3})$. Every remaining edge has a distinct assigned target of size at least eight, so the mass plus edge charge is at most $n$.

Let $\kappa_{ij}\le b_{ij}$ be a metadata-computable sufficient query-plan size for the assigned targets of each common degenerate area-nine block. Query the same sufficient block plan in both alternatives, counting exits outside it if necessary. With weight $\kappa_{ij}/b_{ij}$ on those blocks, and full or half weights on other blocks as appropriate, clip weights of the degenerate common blocks to $9/10$ and charge the excess separately. Hence for the cheaper plan,
\[
D_L(n;\text{instance})\le n^2/40+\sum_{\text{common degenerate area-nine blocks}}(\kappa_{ij}-0.9b_{ij})_++O(n^{5/3}).
\]
The orbit action $(\mathcal L(x),\mathcal R(y))\mapsto(\mathcal L(xg),\mathcal R(g^{-1}y))$ of units preserves product J-class, so one representative per orbit suffices. These orbits are computable from the nonzero quotient. In particular, if each element of the singleton-L endpoint is moved by a right unit (or dually for singleton R), the number of orbits is at most $b_{ij}/2$.

**Restricted sharpness.** For the metadata-defined subclass in which every common degenerate area-nine block has orbit count at most $0.9b_{ij}$ (or a sufficient compressed plan meeting the same bound), the worst-case decision coefficient is $1/40$, for $L=4,5$ and both deterministic models of adaptivity and both side-data models. The upper follows above; the all-order $2\times5$ band lower family of Section 8 satisfies the condition vacuously. This is not an unrestricted sharpness claim.

The [detailed report](../reviews/P03-L4-decision-degenerate-blocks-2026-11-24.md) gives a further local compression based on nonself factorization of a right-zero endpoint $I$ when $l_I=1$, $|I|=p\ge2$. Each $x\in I$ admits $x=a_xt_x$ with $a_x\in I\setminus\{x\}$ and $t_x$ in a strictly higher class, all known from the quotient. Use dependencies within the block when $t_xy$ remains in the other endpoint class, discard lower exterior products that cannot hit an assigned target, and query exit pairs when $t_xy\in K$. For $q=N_J/r_J$ and $h$ distinct L-classes of chosen nonunit factors, this gives a simultaneous target-presence plan of at most $(pq+E_{\rm exit})/2\le(p+h)q/2$ queries, where $E_{\rm exit}$ is the number of distinct exits. The dual holds for singleton R. An upper-band example with trivial unit actions and no exterior indispensable elements shows the orbit condition is not automatic even with balanced statistics. The [executed audit](../experiments/L4-degenerate-block-compression-audit.js) checks the local algorithm and the weighted inequality. The unresolved step is to charge exits globally without counting higher elements multiple times, or otherwise control the residual. No general improvement over $1/36$ is claimed here.

## 11. Strict separation of emptiness and cardinality at L=4,5

**Theorem 13.** For $L=4,5$, in either side-data model and for either deterministic adaptivity regime,
\[
1/40\le\liminf D_L(n)/n^2\le\limsup D_L(n)/n^2
\le (1-2^{-32})^2/36<1/36=\lim C_L(n)/n^2.
\]
Here $D_L$ denotes emptiness decision, $C_L$ cardinality. The decision coefficient is not determined exactly. On sequences with $|K|=o(n)$ the decision upper coefficient improves to $5/189$.

*Proof.* The previous lower and cardinality limits apply. If a fixed exterior indispensable element exists, decide immediately. Otherwise use the local factorization $x=a_xt_x$ in Section 10 for every element of a union of singleton-L regular exterior classes of size at least two. Fix the common right endpoint $J$ with $q$ R-class representatives. On the union of $Pq$ vertices use the same local graph as before, except that when $t_xy\in K$ and $t_x$ belongs to the union, link to $(t_x,y)$ as an internal edge rather than paying an exit query. For each assigned target, witness presence propagates forward along all internal edges and exits, and discarded vertices cannot contain a witness. All queried outputs in the target are genuine first-entry products. Every cycle has at least two vertices (first coordinate changes), so querying one representative per cycle and each distinct exit suffices, with cost at most $\min(Pq,(P+h)q/2)$ where $h$ counts the L-classes of chosen nonunit factors outside the union. The dual holds for singleton R.

First refine Lemma 6: each double-incidence Z vertex requires two distinct edges, and none of these edges serves another double vertex. Thus the surcharge is at most $s|F|/2$. With $s=9$, Theorem 7 and the size-nine sufficient plan give the metadata bound $(n-|K|/2)^2/36+O(n^{5/3})$.

For the small-ideal alternative, choose integer $B>9$. In the union of the size-eight and size-nine plans (both also query sizes at least ten), pay at most $2n^2/B$ for pairs with first L-size or second R-size at least $B$. Partition all regular exterior nonunits into $X$ ($r_i\ge B,l_i<B$), $Y$ ($l_i\ge B,r_i<B$), $Z$ (both below $B$), and both-large. Write $X,Y$ also for their element masses and $R=n-X-Y$. At most $|K|/8$ edges occur since each has a distinct assigned target of size at least eight. Hence incident Z mass is at most $|K|B^2/4$; querying all remaining edges incident to Z costs at most $|K|nB^2/16$, because each edge area is at least eight. Remaining edges are $X\to Y$.

Let $A,C$ be the masses in X with L-size one and nine, and $b,d$ the masses in Y with R-size nine and one. Enlarge the exceptional rectangles of Section 10 to all these class pairs, and use a common sufficient plan for their targets. The average cost outside those rectangles is at most $(XY-Ab-Cd)/10$. In the first rectangle group all A classes, separately for each right endpoint in b. Outside factors have at most $(X-A)+R+n/B$ L-classes: Y has large L-classes, and other elements can be charged individually. The summed grouped cost is at most $b\min(A,(X+R+n/B)/2)/9$. The dual bound is $C\min(d,(Y+R+n/B)/2)/9$. This charging is valid even if exit factors recur for different endpoints, as each count is multiplied by the number of corresponding R-class representatives and those counts sum to $b/9$ (dually $C/9$). Extra queries and overlaps only lower the actual union cost relative to these sums.

For $X,Y>0$, put $a=A/X,c=C/X,\beta=b/Y,\delta=d/Y$. Ignoring $R+n/B$ in the minima, the normalized average is at most $1/10+\beta f(a)+c f(\delta)$, where $f(t)=\min(t/9,1/18)-t/10$. Since $a+c\le1,\beta+\delta\le1$, replacing $a,\delta$ by their minima with $1/2$ can only improve the bound, and then the excess is at most $(a+\delta-2a\delta)/90\le1/180$. Restoring $R+n/B$ adds at most $(R+n/B)(b+C)/18$. The same estimate holds trivially if $X Y=0$. Therefore the main cost is at most $19(n-R)^2/720+(R+n/B)(n-R)/18$. Maximizing the quadratic in $R/n$ gives $5n^2/189+n^2/(18B)$. Including the initial queries, choosing the cheaper complete nonadaptive plan gives
\[
D_L(n;\mathrm{metadata})\le
n^2\left(5/189+2/B+1/(18B)+\frac{|K|}{n}\frac{B^2}{16}\right).
\]
For $|K|=o(n)$ let $B\to\infty$ slowly enough. Otherwise split at $|K|/n=2^{-31}$ using $B=4096$ for the smaller case; its coefficient is $5/189+1/2048+1/2048+1/73728<1/36$, and is smaller than $(1-2^{-32})^2/36$. The larger case uses the refined surcharge bound. This proves a uniform strict asymptotic gap. $\square$

The explicit coefficient is deliberately conservative, not claimed sharp. Both problems still have quadratic worst-case order. See the [full report](../reviews/P03-L4-global-exits-strict-separation-2026-11-24.md) for details and [executed grouped-exit audit](../experiments/L4-grouped-exit-strict-separation-audit.js). This refinement does not make any new historical priority claim.

## 12. Generator sweeps and sharp decision with sublinear ideals

**Theorem 14.** At $L=4,5$, on every sequence of instances with $|K|=o(n)$, exact deterministic decision has a nonadaptive upper bound $n^2/40+o(n^2)$. The coefficient $1/40$ is sharp in this regime (the lower family has fixed-size $K$), in both side-data models. Cardinality has sharp coefficient $1/36$ even in bounded-ideal families. Unrestricted decision satisfies
\[
\limsup_{n\to\infty}D_L(n)/n^2\le(1-1/(2\cdot10^8))^2/36<1/36.
\]
This does not determine the unrestricted optimum or the decision coefficient for every prescribed fixed ideal size.

*Proof.* Early return if the known indispensable contribution is nonempty. Let $A=M\setminus(K\cup G)$, with $G$ the units. There is a positive-word generating set $S$ for the exterior (all elements of $S$ exterior, and all exterior elements generated), containing $G$, which meets at most $|A|/2$ nonunit L-classes. More precisely, process the exterior J-classes in descending order. In a class of size $N$ with L-size $l\ge2$, include every member, using $N/l$ L-classes. In a singleton-L class $I$, each $x$ has a nonself factorization $x=uv$, both factors exterior, and $J_v>I$ (otherwise stability gives $v\mathrel{\mathcal L}x$, hence $v=x$). If $J_u>I$, mark $x$ as generated from above; if $u\in I$, add a directed edge $u\to x$ with multiplier $v$. Every vertex is marked or has an incoming edge from a distinct vertex. Choose one member from every source strongly connected component without a marked vertex. Such components have at least two members, so at most $N/2$ seeds are needed. Induction from the higher classes and graph reachability generates all of $I$. This includes nonregular singleton-L classes and singleton J-classes. The dual gives a set $T$ meeting at most $|A|/2$ nonunit R-classes, with $N/r$ bound for R-size $r\ge2$. The choices are computable from the quotient; these are counts of Green classes met, not bounds on generator cardinality.

Fix a canonical right endpoint $J$ for surviving targets. Query pairs consisting of a nonunit L-class met by $S$ and an R-class in $J$, one representative each. All those targets are detected: take a localized witness $xy\in C$, $y\in J$, and represent $x$ by a word over $S$. Prepend the letters to $y$ from right to left until the first K-entry $su$, where $s$ is a letter and $u$ exterior. The entry must lie in $C$, since a strictly higher K-entry would yield a subsequent known first-entry witness into $C$ with a K factor, contradicting preprocessing. By monotonicity $J_u\le J$; by exterior transport and right localization every first-entry right factor has class at least $J$, so $u\in J$. The letter $s$ cannot be a unit. This gives a queried pair with output in $C$. The converse is immediate because queried pairs have exterior factors. Thus the sweep costs at most the number of nonunit L-classes met by $S$ times $|J|/r_J$. The dual sweep uses $T$. It detects all targets with the specified endpoint, not just the degenerate ones.

Use the two plans and preprocessing of Section 11. For integer $B>9$, pay at most $2n^2/B+|K|nB^2/16$ for large L/R pairs and Z-incident edges. Remaining original edges go from $X$ to $Y$; retain the notation $X,Y,R,A,C,b,d$ of Section 11. The generator lemma gives at most $(X+R)/2+Y/B$ nonunit L-classes and dually $(Y+R)/2+X/B$ R-classes. Replace all remaining blocks with right endpoint in $b$ by right sweeps, common to both plans, and query the other exceptional rectangle $C\times d$ in full. Outside these two disjoint rectangles the averaged rate is at most $1/10$. The main cost is bounded by
\[
XY/10-2Xb/45+Rb/18+Cd/90+bY/(9B).
\]
The dual alternative has bound $XY/10-2YC/45+RC/18+Ab/90+CX/(9B)$. If $Xb\ge YC$, choose the right option; $Cd\le Xb$, so it costs at most $XY/10+b(R/18-X/30)+n^2/(9B)$. If $R\le3X/5$, this is at most $n^2/40+n^2/(9B)$. Otherwise use the raw averaged bound $XY/9$: $n>8X/5+Y$ implies $XY/9\le5n^2/288<n^2/40$. When $Xb<YC$, apply the dual argument. If either $X$ or $Y$ is zero the main cost is zero. All choices and the cheaper final plan depend only on metadata. Including preprocessing gives the uniform bound
\[
D_L(n;\mathrm{metadata})\le n^2(1/40+19/(9B)+(|K|/n)B^2/16).
\]
Let $B\to\infty$ slowly when $|K|=o(n)$. The fixed-layer $2\times5$ lower family of Section 8 realizes the matching coefficient for every sufficiently large order; the one-row count lower family of Section 9 likewise has fixed-size $K$. Finally split at $|K|/n=10^{-8}$. For the smaller case choose $B=1152$, giving $1/40+19/(9\cdot1152)+1152^2/(16\cdot10^8)<(1-1/(2\cdot10^8))^2/36$. For the larger case use the refined surcharge bound in Section 11. This proves the improved unrestricted limsup. $\square$

The [full report](../reviews/P03-L4-generator-sweeps-sharp-small-ideal-2026-11-24.md) and [executed audit](../experiments/L4-generator-sweep-small-ideal-audit.js) record details, 305 endpoint sweeps and 1,795,624 exact numerical checks. No new literature retrieval or priority claim; the positive-density ideal regime and unrestricted decision coefficient remain open.

## 13. Linear Z-edge charge and a stronger unrestricted upper bound

**Theorem 15 (linear small-region sweep charge).** For $L=4,5$, let $k=|K|$ and $m=|M\setminus(K\cup G)|$, where $G$ is the unit group. For every integer $B\ge132$,
\[
D_L(n;\mathrm{metadata})\le m^2\left(\frac1{40}+\frac5{18B}+\frac1{B^2}\right)+\frac{mk(B-1)}{20}.
\tag{A}
\]
The upper algorithm is nonadaptive and uses only reduced side data. In particular, for both deterministic adaptivity regimes and both structural side-data models,
\[
\frac1{40}\le \liminf D_L(n)/n^2
\le\limsup D_L(n)/n^2\le
\frac{(1-1/15000)^2}{36}<\frac1{36}
=\lim C_L(n)/n^2.
\]
On sequences with $k=o(n)$ the upper bound is $m^2/40+O(n^{3/2}\sqrt{k})$. The unrestricted sharp decision coefficient remains open.

*Proof.* Use the metadata-only pretests of Section 5, the two-plan arithmetic inference of Section 9, and the generator-class sweeps of Theorem 14. The proof follows in four steps.

### Two plans and a weighted target budget

Pretest the fixed indispensable contribution; if nonempty, return immediately. Otherwise the exterior is E-free. Use P8 and P9 from Sections 9–12, including all unresolved targets of size >=10 in both. Each target has precisely one canonical ordered endpoint pair. For an edge e of the union, let w_e=1 if both plans use it, 1/2 if just one does, and t_e be the total size of distinct selected targets assigned to it. Then 10 w_e<=t_e: a single-plan edge has at least one target of size >=8, a common edge either serves a target of size >=10 or distinct targets of sizes 8 and 9. Distinct edges have disjoint target sets. Consequently sum_e w_e<=k/10. This is an amortized target charge for the average of two sufficient plans, not a count of edges in a single plan.

Partition ALL regular exterior nonunits by Green dimensions into X (r>=B,l<B), Y (l>=B,r<B), Z (both <B), and W (both >=B). Write X,Y,Z,W for their masses and R=m-X-Y, so W<=R. Use m rather than n since neither K nor units are needed as oracle factors or nonunit generator classes.

### High-dimension and Z sweep replacement

For every target of either plan with first endpoint l_i>=B or second endpoint r_j>=B, use the dual left or ordinary right sweep of Theorem 14 for that endpoint. If both conditions hold choose either; paying all such endpoints is a valid upper bound. Pay the union as common preprocessing of both plans. By the half-class lemma,
\[
\sigma_L\le(X+R)/2+Y/B,\quad
\sigma_R\le(Y+R)/2+X/B,\quad \sigma_L,\sigma_R\le m/2.
\]
Sum the left sweeps over the at most (Y+W)/B left class representatives and right sweeps over at most (X+W)/B right class representatives:
\[
H\le [(Y+W)(Y+R)+(X+W)(X+R)]/(2B)
+[(Y+W)X+(X+W)Y]/B^2.
\]
Also H<=m^2/B by the global half-class bounds. Using W<=R and X+Y+R=m, the first numerator is <=m^2+R^2-2XY and the second <=m^2/2 (since 2XY+R(X+Y)<=m(X+Y)-(X+Y)^2/2<=m^2/2). Thus
\[
H\le (m^2+R^2-2XY)/(2B)+m^2/(2B^2). \tag{B}
\]

For any remaining edge incident to Z, choose one Z endpoint and replace the canonical block by its sweep, for whichever plan(s) originally contained that edge. All targets assigned to that edge are detected simultaneously, since the sweep detects every surviving target with that canonical endpoint. If both endpoints are in Z choose one; this includes Z-to-Z edges, with no assumption of distinct endpoints. For a Z vertex J, N_J/r_J<=l_J<=B-1 and N_J/l_J<=r_J<=B-1 by Green incidence. The replacement therefore costs <=m(B-1)/2 per edge, with no dependence on the number of targets on that edge. The two-plan average charge is
\[
Q_Z\le m(B-1)\sum_e w_e/2\le mk(B-1)/20. \tag{C}
\]
Importantly, this sweep is included in just the original plan for single-plan edges, not forced into both. Overlaps between sweeps, high-endpoint queries and remaining canonical representatives can only reduce the actual query union. All positions and plan choices are metadata-defined. Additional detected targets may be ignored. No adaptive tracing of a witness is required.

### Main X-to-Y edges and combined charge

All remaining original edges are X->Y. Let b,d be the Y masses with r=9,1, and C,A the X masses with l=9,1. As in Theorem 14, the right sweep option (all assigned targets with right endpoint in b, common in both plans) bounds average remaining cost by
\[
Q_{\rm main}\le XY/10-2Xb/45+Rb/18+Cd/90+bY/(9B).
\]
The dual is XY/10-2YC/45+RC/18+Ab/90+CX/(9B). If Xb>=YC and R<=3X/5, use Cd<=YC<=Xb and obtain Q_main<=XY/10+Y^2/(9B); if Xb<YC and R<=3Y/5 obtain the dual. In the complementary cases use the raw average XY/9; from m>8X/5+Y or m>X+8Y/5 obtain Q_main<=5m^2/288. If X=0 or Y=0 there is no main edge.

For either sweep case combine (B) with Q_main, set alpha=1/10-1/B, beta=1/(9B), F=alpha^2/[4(alpha-beta)]. Completing the square gives alpha XY+beta Y^2<=F(X+Y)^2 (and dually). Since B>=132, alpha>beta, F>=alpha/4>=1/(2B), and m^2-(m-R)^2>=R^2. Therefore
\[
H+Q_{\rm main}\le [F+1/(2B)+1/(2B^2)]m^2
\le (1/40+5/(18B)+1/B^2)m^2,
\]
where F=(alpha+beta+beta^2/(alpha-beta))/4 and beta^2/[4(alpha-beta)]<=1/(2B^2). In the raw fallback H<=m^2/B and 5/288+1/B<=1/40 for B>=132. The zero-main case is immediate from the same crude H bound. Adding (C), then selecting the cheaper complete nonadaptive plan, proves (A). No assumption on k/n was used.

### Density and finite-size consequences

Choose B=max(132,ceil(sqrt(n/k))) on k=o(n), k>=1. This gives D<=m^2/40+O(n^(3/2)sqrt(k)); for bounded k this is O(n^(3/2)) remainder. Combining (A) with the previous uniform refined surcharge bound (n-k/2)^2/36+O(n^(5/3)), split at epsilon=1/7500. If k/n<=epsilon, take B=208 and m<=n. The resulting coefficient is
\[
1/40+5/(18*208)+1/208^2+207/(20*7500)
=0.02773858399079553\ldots
<(1-1/15000)^2/36=0.027774074197530862\ldots .
\]
Otherwise the previous refined surcharge bound supplies the latter coefficient plus o(1), uniformly. This improves the explicit strict gap to about 3.70358e-6 (previously about 2.77778e-10). The relative gap improvement is >13000, not a 13000-fold reduction in query cost.

For a sequence k/n->rho, the upper coefficient is bounded by the minimum of (1-rho/2)^2/36 and the infimum over integer B>=132 of
\[
(1-\rho)^2(1/40+5/(18B)+1/B^2)+\rho(1-\rho)(B-1)/20,
\]
using m<=n-k. The old refined bound already implies an upper coefficient <=1/40 if rho>=2(1-sqrt(9/10)) (approximately 0.1026334). This is an upper bound, not a matching lower bound at any prescribed positive density. The remaining obstruction is the intermediate positive-density regime: B large makes the Z sweep charge linear in B but still positive, while B small leaves a nonvanishing high-dimension charge. The new proof does not establish a universal 1/40 or disprove it.

The lower bound and cardinality equality follow from Sections 8–9. $\square$

See the [detailed proof and scoped priority search](../reviews/P03-L4-linear-Z-sweep-positive-density-2026-11-24.md) and [executed exact audit](../experiments/L4-linear-Z-sweep-audit.js) (1,407,900 synthetic mass configurations, 256 target-charge cases, 3,361 Green-size cases, exact BigInt rational comparisons, PASS). No new monoid enumeration, formal certification or independent external refereeing was performed in this round. The absolute gap improvement is small; the explicit guaranteed gap is over 13,000 times the previous guaranteed gap, not a 13,000-fold reduction in queries. The source-evidence correction v1.11 remains controlling.

## 14. Six-coordinate weighting and hybrid mixed-region charge

**Theorem 16 (six-plan mixed-region hybrid).** At $L=4,5$, use the metadata-only pretests and put $m=|M\setminus(K\cup G)|$. Let $h$ be the sum of the sizes of surviving unresolved targets of size at least 10, and $t$ the sum of sizes of surviving targets in $\{2,3,4,6,8,9\}$. Put $\eta=h+t/2$. For an integer $B>9$, partition the regular exterior nonunits into $X,Y,Z,W$ as in Section 13, using the same letters for their masses, and put $R=m-X-Y$. Define
\[
\begin{aligned}
H_0&=(m^2+R^2-2XY)/(2B)+m^2/(2B^2),\\
M_0&=\min\{XY/9,\;XY/10+\max(0,Y(R/18-X/30+Y/(9B)),\\
&\hspace{43mm}X(R/18-Y/30+X/(9B)))\},\\
S_0&=(\max(X,Y)+R)/2+\min(X,Y)/B.
\end{aligned}
\]
There is a deterministic nonadaptive reduced-data decision plan of cost at most
\[
H_0+M_0+\min\{(X+Y)R/9,\;\eta(B-1)S_0/10\}
+\eta(B-1)^2/10. \tag{D}
\]
For every integer $B\ge132$ there is also a plan of cost at most
\[
m^2(1/40+5/(18B)+1/B^2)+m\eta(B-1)/20. \tag{E}
\]
Consequently, $\eta=o(n)$ suffices for cost $m^2/40+o(n^2)$ even when $|K|$ is not sublinear. More generally the same conclusion holds when the weighted number of distinct selected canonical edges defined below is $o(n)$. The unrestricted bound improves to
\[
\frac1{40}\le\liminf D_L(n)/n^2\le\limsup D_L(n)/n^2
\le\frac{(1-11/39500)^2}{36}
=\frac{1559381121}{56169000000}
<\frac1{36}=\lim C_L(n)/n^2.
\tag{F}
\]
This holds for both deterministic adaptivity regimes and structural side-data models. The general sharp coefficient is not determined.

*Proof.* Return immediately if the fixed indispensable contribution is nonempty. Thus the exterior is E-free and the half-class generator and sweep lemmas apply. Use all six sufficient plans from Section 9: each queries unresolved sizes at least 10 and one of the coordinates $2,3,4,6,8,9$. Give the respective plans weights $1/10,1/10,1/10,1/5,1/4,1/4$. A weighted average is only a deterministic cost bound: choose the cheapest complete sufficient plan using metadata before any replies.

**Edge weights.** For a distinct canonical edge $e=(i,j)$ let $w_e$ be the sum of weights of plans using it and $d_e=l_i r_j$ its area. Each surviving selected target is assigned to a unique canonical edge; the size domination in Lemma 5 gives $|C|\le d_e$. If an edge contains a target of size at least 10, it has $w_e=1$, and the number of such edges is at most $h/10$. Otherwise its weight is the sum of weights of the distinct selected sizes assigned there. Each size $s$ has weight at most $s/20$. Thus, writing $\omega=\sum_e w_e$, we have $\omega\le h/10+t/20=\eta/10$.

For areas $d_e=1,\ldots,8$, cumulative weights of coordinates at most $d_e$ are respectively $0,0.1,0.2,0.3,0.3,0.5,0.5,0.75$, all at most $d_e/10$. At area 9, weight exceeds 0.9 only if all six coordinates are present. The area-nine shape $(3,3)$ cannot support size eight: $l_Cr_C=8|\mathcal H(c)|$, with both factors at most three, has no solution. Hence the only exceptions to $w_e/d_e\le1/10$ are shapes $(1,9),(9,1)$ with targets in every one of the six distinct size groups, whose total target mass is at least $32$. Every edge satisfies $w_e/d_e\le1/9$. At area at least ten the first inequality follows from $w_e\le1$. No assumption is made that all combinatorially feasible target sets are realizable monoids.

**High and main edges.** Remove the edges with $l_i\ge B$ or $r_j\ge B$ by the same common endpoint sweeps as in Section 13. Their cost is at most $H_0$, by inequality (B) of that section. The remaining edges are $X\to Y$, $X\to Z$, $Z\to Y$, $Z\to Z$. The proof of the main estimate in Section 13 uses only that outside the exceptional rectangles the weighted rate is at most $1/10$ and everywhere at most $1/9$. It therefore applies verbatim to the six-plan average. In detail, retain the notation $b,d,C,A$ of Section 12. If $Xb\ge YC$, a common right sweep for all assigned targets on endpoints in $b$ and full queries of the other exceptional rectangle $C\times d$ give an average main cost at most $XY/10+b(R/18-X/30+Y/(9B))$ (use $Cd\le YC\le Xb$). Bound the correction by $Y\max(0,R/18-X/30+Y/(9B))$. If $Xb<YC$, the dual gives $X\max(0,R/18-Y/30+X/(9B))$. In either case the raw weighted main plan costs at most $XY/9$. Choose between raw and compressed main, hence $M_0$. Zero-main cases are immediate.

**Hybrid small-region charge.** Query $Z\to Z$ blocks directly, in their original plans. Each such block has at most $(B-1)^2$ representatives, because $N_i/l_i\le r_i$ and $N_j/r_j\le l_j$. Thus their weighted cost is at most $(B-1)^2\omega\le\eta(B-1)^2/10$. No sweep is necessary for these blocks. For mixed edges $X\to Z$ or $Z\to Y$ the direct weighted cost is at most $(X+Y)Z/9\le(X+Y)R/9$. Alternatively sweep at the Z endpoint in the original plan(s); a right sweep costs at most $(B-1)\sigma_L$ and a left sweep at most $(B-1)\sigma_R$. The half-class lemma gives
\[
\sigma_L\le(X+R)/2+Y/B,\qquad
\sigma_R\le(Y+R)/2+X/B.
\]
Their larger bound is $S_0$ since $B>9$. Summing the weighted sweep charges costs at most $(B-1)S_0\omega$. Choose the smaller of direct and sweep alternatives for the mixed edges. Paying possible duplicate queries only increases the upper estimate. Every replacement remains sufficient for the targets assigned to it; additional detected targets can be ignored. All choices are based on supplied metadata, and the weighted average bounds the minimum cost. This proves (D).

Alternatively sweep every Z-incident edge, including Z-to-Z, at cost at most $m(B-1)\omega/2$. Combining the high and main charges by the exact same algebra in Section 13 yields (E) for $B\ge132$. This reasoning also proves (E) with its last term replaced by $m(B-1)\omega/2$. Choosing $B=\max(132,\lceil\sqrt{n/\max(1,\eta)}\rceil)$, or the analogous choice with $\omega$, proves the stated sublinear-parameter conclusion.

**Uniform coefficient.** In the regime $\eta/n\le1/1975$, fix $B=190$. If $m=0$ there are no queries; otherwise let $x=X/m$, $y=Y/m$, $r=1-x-y=R/m$. Divide (D) by $n^2$ and bound $m^2/n^2\le1$, $m\eta/n^2\le1/1975$. The last (Z-to-Z) term is $O(n)$ before division since $\eta\le k\le n$ and $B$ is fixed. The remaining coefficient is at most
\[
\begin{aligned}
f(x,y)={}&(1+r^2-2xy)/(2B)+1/(2B^2)\\
&+\min\{xy/9,xy/10+\max(0,y(r/18-x/30+y/(9B)),x(r/18-y/30+x/(9B)))\}\\
&+\min\{(x+y)r/9,(B-1)/(10\cdot1975)[(\max(x,y)+r)/2+\min(x,y)/B]\}.
\end{aligned}
\]
The exact rational interval certificate in the linked script proves $f(x,y)\le27760/10^6$ on the entire closed triangle $x,y\ge0,\ x+y\le1$, not merely on sampled points. For reproducibility, partition $[0,1]^2$ into dyadic squares recursively. For a box $[a/D,(a+1)/D]\times[b/D,(b+1)/D]$, discard if $a+b>D$. In the rest let $u=a+1$, $v=b+1$, $R'=D-a-b$. Then $r\le R'/D$. Bound positive products by upper endpoints, negative products in the high charge by lower endpoints, each positive-part correction by upper multiplier and upper bracket (or zero), and the direct mixed factor $x+y$ by $\min(D,u+v)/D$. Both max and min preserve upper bounds. The code implements these substitutions with common positive denominator $180B^2(1975)D^2$ and exact integer comparisons. An accepted box satisfies its upper bound $\le27760/10^6$; otherwise subdivide into four closed squares. The executed cover has 10,973 visited boxes, 8,140 accepted leaves, 90 excluded leaves, depth at most 15 (below the explicit failure depth 18). Therefore the union of the accepted boxes covers the feasible triangle. This is a finite exact arithmetic proof of the continuous bound, conditional on the displayed inequalities and the audited implementation, not a floating-point grid extrapolation.

For $\eta/n>1/1975$, use the size-nine plan and the refined surcharge proof of Section 11. With $d_9$ its number of surviving targets, the sharper bound before discarding metadata is $(a+9d_9/2)^2/36+O(n^{5/3})$, $a=|A_{\rm reg}|\le n-k$. Since $9d_9\le0.9h+t$ and $h+t\le k$,
\[
a+9d_9/2\le n-0.55h-0.5t\le n-0.55\eta.
\]
Consequently the limsup is at most $(1-11/39500)^2/36$. The certificate bound in the first regime is strictly below this rational coefficient. Uniform remainders permit the split for all orders. Inherited lower and cardinality results give (F). $\square$

See the [detailed report](../reviews/P03-L4-six-plans-mixed-Z-hybrid-2026-11-28.md) and [executed exact certificate](../experiments/L4-mixed-Z-hybrid-certificate.js). The certificate is a rational interval covering, not numerical point sampling. No new historical priority claim or external review.

## 15. Weighted triangle charge for double-role vertices

**Theorem 17 (weighted triangle charge and residual exceptional blocks).** At $L=4,5$, retain the six plans and the notation $m,h,t,\eta,X,Y,Z,R$ of Sections 13–14. All quantities used to choose a plan are metadata-defined. For integer $B>9$, put
\[
\begin{aligned}
H_1&=\min\{H_0,m^2/B\},\qquad W_0=Z+5\eta/6,\\
F_0&=\frac1{10}\max\{(X+Y)W_0,\ XY+W_0\max(X,Y)\},\\
J_0&=\max\{0,\ Y(R/18-X/30+Y/(9B)),\\
&\hspace{31mm}X(R/18-Y/30+X/(9B))\},\\
\Delta&=\min\{XY/90,J_0\},\\
T_0&=\min\{(X+Y)Z/90,\ m\eta(B-1)/160\}.
\end{aligned}
\]
Here $H_0$ is the high-dimension charge in Theorem 16, and $Z$ denotes the mass of the small-dimension regular region. There is a deterministic nonadaptive reduced-data decision plan of cost at most
\[
H_1+F_0+\Delta+T_0+\eta(B-1)^2/10. \tag{G}
\]
In particular $F_0\le(m+5\eta/6)^2/40$. Taking the minimum with the plan in Theorem 16 improves the unrestricted leading upper bound:
\[
\frac1{40}\le\liminf D_L(n)/n^2\le\limsup D_L(n)/n^2
\le\frac{(1-11/18500)^2}{36}
=\frac{341843121}{12321000000}<\frac1{36}=\lim C_L(n)/n^2. \tag{H}
\]
The bounds hold in both structural side-data models and both deterministic adaptivity regimes. The unrestricted sharp coefficient remains open.

*Proof.* Use the metadata-only pretests and return immediately if the fixed indispensable contribution is nonempty. Use the six sufficient plans with weights from Theorem 16 and their distinct canonical edges with weights $w_e$. Recall $10\sum w_e\le\eta$. The weighted rate $w_e/(l_i r_j)$ is at most $1/10$ except for area-nine edges of shapes $(1,9),(9,1)$ whose weight is 1; call these edges exceptional. Each requires targets from all six selected small-size coordinates and hence target mass at least 32, contributing at least 16 to $\eta$. Distinct edges have disjoint assigned target sets. Clip an edge weight to $\bar w_e=\min(w_e,l_i r_j/10)$. This is an analytical modification, not by itself a sufficient query plan. Query high-dimension edges by the common endpoint sweeps from Section 13, with cost at most $H_1$, and pay the direct $Z\to Z$ charge at most $\eta(B-1)^2/10$ as in Section 14. The remaining graph has edges $X\to Y$, $X\to Z$, $Z\to Y$.

**Local triangle bound.** Measure rates in units of $1/10$: the central rate is $c=10\bar w_{xy}/d$, with $d=\lambda\rho$, $\lambda=l_x$, $\rho=r_y$ for $x\in X,y\in Y$. An absent edge has rate zero. From the cumulative six-plan weights (Section 14),
\[
0\le c\le\min(1,2d/(d+6)).
\tag{I}
\]
For $d=1,2,3,4,5$ the maximum rates are $0,1/2,2/3,3/4,3/5$ respectively; for $d\ge6$ clipping alone suffices. The same inequality holds if we add artificial central edges of rate 1 at areas at least 9, as used below.

For a vertex $z\in Z$ of mass $N>0$ and dimensions $l,r$, let $a=10\bar w_{xz}$ and $b=10\bar w_{zy}$ (zero for an absent edge), $p=a/(\lambda r)$, $q=b/(l\rho)$. Then $0\le a,b\le10$ and $0\le p,q\le1$. If both are positive, $N\le lr=ab/(dpq)$. Set $N'=N+5(a+b)/6$ and $p'=Np/N'$, $q'=Nq/N'$. Because $(5/6)(1/a+1/b)\ge1/6$,
\[
p'+q'\le (p+q)/(1+dpq/6)
\le \max\{1,12/(d+6)\}.
\]
The last maximum follows because the fractional-linear function has its maximum at a corner of $[0,1]^2$ (maximize in one variable, then the other). By (I), $c+p'+q'\le2$. Each modified rate is at most 1. If one mixed edge is absent, simply set $N'=N,p'=p,q'=q$; the same conclusion holds without surcharge. Zero mass contributes nothing. This is a local statement for a fixed pair $x,y$; it does not require actual monoid realizability of arbitrary numerical dimensions.

**Global clipped graph estimate.** First concentrate the entire $X$ mass at a vertex maximizing the linear coefficient of the clipped graph expression with $Y,Z$ fixed; then concentrate the $Y$ mass analogously. The expression cannot decrease. This is a numerical relaxation; only the $Z$ masses need to obey the Green incidence bound. For the resulting pair $x,y$, apply the preceding local charge to each doubly incident $z$. Distinct such vertices use distinct mixed edges, so their total charge is at most
\[
(5/6)\,10\sum_{\text{mixed }e}\bar w_e\le 5\eta/6.
\]
Thus $\sum_zN'_z\le W_0$. If $X\ge Y$, the inequalities $p',q'\le1$ and $p'+q'\le2-c$ give $p'X+q'Y\le X+(1-c)Y$. The scaled graph cost is bounded by
\[
cXY+W_0[X+(1-c)Y]\le\max\{(X+Y)W_0,\ XY+XW_0\},
\]
since the expression is affine in $c\in[0,1]$. Exchange the sides for $Y\ge X$. If either side is empty the remaining one-sided mixed charge is at most $(X+Y)Z/10$ without concentration. Dividing by 10 gives $F_0$. Each product in its definition is at most $(X+Y+W_0)^2/4$, by the elementary two-factor quadratic inequality. Hence $F_0\le(m+5\eta/6)^2/40$. The estimate also holds when artificial central edges of area at least 9 and rate 1 are added, because their rates obey (I) and only the mixed edges incur the surcharge.

**Actual central plan.** Retain the masses $A,C$ of left classes in $X$ with $l=1,9$ and $d_1,b_1$ of right classes in $Y$ with $r=1,9$. For the analytical clipped graph, raise the central rate to 1 (scaled) for every pair with $l_i=9$ or $r_j=9$, including absent pairs. All added areas are at least 9, so the preceding estimate still applies. In unscaled units its main contribution includes $Xb_1/10$ and $CY/10$, counting overlaps only once. This artificial cost is a bound, not a query obligation.

The raw actual main plan costs at most the artificial clipped main expression plus $(Ab_1+Cd_1)/90\le XY/90$. If $Xb_1\ge YC$, replace every main block having right endpoint in $b_1$ by common right sweeps. Their cost is at most $b_1((X+R)/2+Y/B)/9$. The remaining main excess over the artificial graph comes only from $C\times d_1$, bounded by $Cd_1/90$. Subtract the artificial $Xb_1/10$ from the new cost and use $Cd_1\le YC\le Xb_1$ to bound the net increase by $b_1(R/18-X/30+Y/(9B))$. This is at most the positive part of $Y(R/18-X/30+Y/(9B))$. If $Xb_1<YC$, the dual replacement gives the positive part of $X(R/18-Y/30+X/(9B))$. Take the cheaper of this sweep alternative and the raw main plan. Its excess is at most $\Delta$. Thus no claim is made that clipped exceptional edges alone are sufficient. If all actual main edges are nonexceptional, no artificial enlargement or main correction is needed.

**Mixed exceptional excess.** In the mixed regions query the original weighted blocks directly. The difference between original and clipped cost is precisely bounded by $(1/90)\sum_{e\ {\rm mixed,\ exceptional}}N_iN_j$, where the sum is over distinct ordered edges. This is at most $(X+Y)Z/90$. On an exceptional edge the Z endpoint has one Green dimension at most 9 and the other at most $B-1$, giving $N_z\le9(B-1)$. The other endpoint mass is at most $m$, so the difference per edge is at most $m(B-1)/10$. There are at most $\eta/16$ exceptional edges, since the disjoint target budgets each contribute at least 16 to $\eta$. Thus the mixed excess is at most $T_0$. The high, central, mixed and ZZ replacements preserve the presence detection guarantee separately in each of the six sufficient plans. Paying overlapping query sets only enlarges the bound. Compute their sizes from metadata and choose the cheapest complete plan: its cost is at most their weighted average. This proves (G).

**Uniform coefficient.** For $\eta/n\le1/925$ set $B=200$. The ZZ term is uniformly $O(n)$ with fixed $B$. If $m=0$ there are no unknown queries. Otherwise put $x=X/m$, $y=Y/m$, $r=1-x-y$, $\epsilon=1/925$. Set
\[
\begin{aligned}
H&=\min\{(1+r^2-2xy)/(2B)+1/(2B^2),1/B\},\\
J&=\max\{0,y(r/18-x/30+y/(9B)),x(r/18-y/30+x/(9B))\},\\
W&=r+5\epsilon/6,\qquad
F=\max\{(x+y)W,xy+W\max(x,y)\}/10.
\end{aligned}
\]
Using $m/n\le1$, $Z/m\le r$, $m\eta/n^2\le\epsilon$, division of (G) by $n^2$ bounds the coefficient up to $O(1/n)$ by
\[
f_{\rm new}=H+F+\min(xy/90,J)+\min((x+y)r/90,\epsilon(B-1)/160).
\]
In particular the replacement $W=r+5\epsilon/6$ is justified after multiplication by $m^2/n^2$, not by assuming $\eta/m\le\epsilon$. Theorem 16, with the sharper common high charge $H$, gives the independent alternative
\[
f_{\rm old}=H+\min(xy/9,xy/10+J)
+\min((x+y)r/9,\epsilon(B-1)[(\max(x,y)+r)/2+\min(x,y)/B]/10).
\]
The exact rational certificate in the linked program proves
\[
\min(f_{\rm new},f_{\rm old})\le27720/10^6
\]
on the entire closed triangle $x,y\ge0,x+y\le1$. It subdivides dyadic boxes, discarding a box only if its lower coordinates sum to more than one. For a box $[a/D,(a+1)/D]\times[b/D,(b+1)/D]$, the program uses upper endpoints for nonnegative products, lower endpoints in negative products in $H$, $r\le(D-a-b)/D$, $x+y\le\min(D,a+b+2)/D$, and positive parts of upper brackets for the correction $J$. Both maxima and minima preserve these upper bounds. All comparisons have common denominator $1440B^2(925)D^2$ (each coded divisor divides it), with exact BigInt arithmetic. All leaves are either excluded or certified; there are 11173 visited boxes, 8290 accepted leaves, 90 excluded leaves, deepest level 12. No floating-point sampling is used for this certificate. The numerical threshold is strictly below $(1-11/18500)^2/36$.

For $\eta/n>1/925$, apply the refined size-nine plan as in Theorem 16. The count $d_9$ of surviving targets in that plan satisfies $9d_9\le0.9h+t$; hence its refined bound $(|A_{\rm reg}|+9d_9/2)^2/36+O(n^{5/3})$ is at most $(n-0.55\eta)^2/36+O(n^{5/3})$, using $h+t\le k$ and $|A_{\rm reg}|\le n-k$. This proves (H), with uniform remainders and the inherited lower bound and cardinality equality. $\square$

**Consequences for positive-density ideals (sufficient conditions, not a sharp lower bound at prescribed density).** On a sequence of instances choose integers $B\to\infty$ with $B=o(\sqrt n)$. Then high and ZZ charges are $o(n^2)$. If the mixed exceptional mass product $\sum_{e\ {\rm mixed,\ exceptional}}N_iN_j=o(n^2)$, and when $Xb_1\ge YC$ we have $R\le3X/5$ (or when $Xb_1<YC$, $R\le3Y/5$), the chosen main sweep correction is at most $m^2/(9B)$. Therefore
\[
D_L(n;\mathrm{metadata})\le(m+5\eta/6)^2/40+o(n^2)
\le(n-k/6)^2/40+o(n^2).
\]
The actual branch-specific correction, rather than the maximum over both alternatives in $\Delta$, is used here. Alternatively if the sum of the mass products of all remaining exceptional edges is $o(n^2)$, use the original clipped graph without artificial edges and pay the total actual excess; the same conclusion holds without the residual mass condition. Neither condition requires $k=o(n)$ or $\eta=o(n)$. In particular, a fixed positive ideal density under these conditions gives a strict improvement over the coefficient $1/40$ as an upper bound. These are conditional upper estimates, not assertions that the conditions are automatic. The inherited bounded-ideal lower family has no exceptional edges and attains the worst-case $1/40$ coefficient within the latter broad subclass.

See the [detailed report](../reviews/P03-L4-weighted-triangle-double-role-Z-2026-11-28.md) and [executed exact certificate](../experiments/L4-weighted-triangle-charge-certificate.js). The full coefficient $1/40$ is still open; the numerical counterexample to the naive local charge is not an algebraic lower bound.

## 16. Local generator sweeps and quadratic charge

**Theorem 18 (local sweeps and improved quadratic charge).** Retain the hypotheses of Theorems 14–17, the six plan weights, and the notation $m,k,h,t,\eta$. Let $d_9$ count the surviving unresolved targets assigned to the size-nine plan (including sizes at least ten). Define the metadata parameter
\[
\delta=k-9d_9/2.
\]
For $L=4,5$ the following hold.

(a) For a fixed canonical right endpoint $J$ and a collection of assigned left endpoints $I$, a right generator sweep need use only the nonunit generator L-classes in the union of their upper sets in ambient J-order. The dual holds.

(b) In the clipped graph of Theorem 17 (including its artificial central rates at area at least nine), the cost is at most
\[
F_1(Z+5\eta/9)\le(m+5\eta/9)^2/40,
\]
where, writing $P=\max(X,Y),\,T=X+Y$,
\[
F_1(W)=\frac1{10}\max\{TW,XY+WP,\ \max_{1\le d\le8}(c_dXY+W\max(P,9T/(9+d)))\},
\]
and $(c_1,\ldots,c_8)=(0,1/2,2/3,3/4,3/5,5/6,5/7,15/16)$. Thus in (G) one can replace $F_0$ by $\min(F_0,F_1(Z+5\eta/9))$ and $T_0$ by
\[
T_\delta=\min\{(X+Y)Z/90,\ m\delta(B-1)/275\}.
\]
Consequently the unrestricted leading coefficient improves to
\[
1/40\le\liminf D_L(n)/n^2\le\limsup D_L(n)/n^2
\le (1-1/1150)^2/36=146689/5290000<1/36.
\tag{J}
\]

(c) There is also a different nonadaptive plan, incorporating sweeps as graph edges, with
\[
D_L(n;\mathrm{metadata})\le
H_1+m^2/(9B)+(m+\eta/2)^2/40+T_{\rm loc}
+\eta(B-1)^2/10. \tag{K}
\]
For this plan partition ALL exterior nonunit J-classes (including nonregular ones) by the same dimensions into $X,Y,Z,W$, let $R=m-X-Y$, and use the formula for $H_1$ from Section 15 with these masses. The only residual exceptions are $X\to Z$ of shape $(1,9)$ and $Z\to Y$ of shape $(9,1)$. For each right endpoint $J$ in the first family let $P_J$ be the total mass of its distinct exceptional left endpoints, let $\sigma_J$ be the number of nonunit L-classes met by the fixed exterior generator set $S$ in their union of upper sets, and define
\[
T_{\rm loc}=\sum_J\frac{N_J}{9}[\min(P_J,\sigma_J)-0.9P_J]_+
+\text{dual sum for the second family}.
\]
The dual sum uses the fixed R-class generator set and the mass of the exceptional right endpoints. Here $[x]_+=\max(x,0)$. In particular $0\le T_{\rm loc}\le T_\delta$. The bound applies to both structural models and both deterministic adaptivity regimes; (J) does not settle the unrestricted coefficient.

*Proof.*

**Local sweep.** In the proof of Theorem 14, a localized witness has $x\in I,y\in J$. Every letter of a positive word for $x$ lies in a J-class at least $I$, by ideal monotonicity. The first K-entry of the word prepended to $y$ must lie in the target $C$, and its exterior suffix must still lie in $J$, exactly as in Theorem 14. The entering letter belongs to the indicated upper set. Thus the restricted pairs suffice; any response in $C$ is a genuine first-entry witness. Taking a union of upper sets handles multiple left endpoints for one right endpoint. The bound on generator L-classes in any ambient class $I'$ is $N_{I'}/\max(l_{I'},2)$ by the per-class SCC lemma of Section 12; unit letters need not be queried. The dual is identical. All restrictions depend only on the supplied quotient and ideals. For exceptional left endpoints with $l_I=1$ and total mass $P_J$, their own contribution is at most $P_J/2$; a sufficient condition for $\sigma_J\le0.9P_J$ is that the remaining nonunit classes in the union of upper sets contribute at most $0.4P_J$ to the generator-class bound. This condition is not assumed automatic.

**A sharper quadratic triangle estimate.** Keep the clipped rates $c,p,q$ and mixed numerators $a,b$ of Section 15. For positive mixed rates we have $N\le ab/(dpq)$. Use a charge $s(a+b)$, with $s=5/9$, rather than $5(a+b)/6$. For $N'=N+s(a+b)$, $p'=Np/N'$, $q'=Nq/N'$ and nonnegative masses $U,V$, we have
\[
p'U+q'V\le\frac{pU+qV}{1+(sd/5)pq}\le\max\{U,V,(U+V)/(1+sd/5)\}.
\tag{L}
\]
The first inequality uses $1/a+1/b\ge1/5$ because $a,b\le10$; the second maximizes a fractional-linear function in each variable in turn on the unit square, hence at a corner. If one edge is absent use no charge and the bound $\max(U,V)$. Concentrate X and Y as in Section 15. The total charged Z mass is at most $Z+s\eta$, as distinct mixed edges are charged at most once. For $d\le8$ the central rate is bounded by $c_d$ from the cumulative six-plan weights; for $d\ge9$ use $c\le1$ and $(1+d/9)^{-1}\le1/2$. If the central edge is absent, the direct clipped cost is at most $(X+Y)Z/10$. This proves the formula for $F_1$. Empty X or Y is covered by the same direct bound.

To justify the square bound, the term $cUV+W\max(U,V)$ is at most $(U+V+W)^2/4$ since $c\le1$. For the other term write $T=U+V$ and $u=9/(9+d)$. Then $cUV+uWT\le cT^2/4+uWT$. This is at most $(T+W)^2/4$ whenever $u\le1/2$ or $c\le4u(1-u)$. Indeed the difference times four is $(1-c)T^2+(2-4u)TW+W^2$, which is nonnegative by completing the square. The eight exact comparisons $c_d\le4u(1-u)$ are elementary and included in the audit. The original Section 15 bound also remains valid, so take the minimum. The actual main correction $\Delta$ is unchanged; artificial central rates of 1 only occur at areas at least 9, already included. This argument does not assert that a clipped graph is a sufficient oracle plan.

**Refined exceptional budget.** Since $d_9$ counts targets of size 9 or at least 10, each such target of size $s$ contributes $s-4.5$ to $\delta$; any other target contributes its whole size. Other ideal mass contributes nonnegatively. Thus $\delta\ge0.55\eta$. An exceptional edge needs six distinct targets, one of each size $2,3,4,6,8,9$, of total mass at least 32. These contribute $32-4.5=27.5$ to $\delta$. Every additional target contributes nonnegatively and assigned target sets of distinct edges are disjoint. Hence the total number of exceptional edges is at most $2\delta/55$. For a mixed exceptional edge its excess above the clipped cost is at most $m(B-1)/10$ (Section 15). Summing proves $T_\delta$. This replaces the coarser estimate based on $\eta/16$ exceptional edges.

**Integrated sweep graph.** For (K) use the partition of all exterior nonunit classes specified in the statement; canonical targets still have regular endpoints. The high-dimension estimate $H_1$ from Section 13 is valid with these enlarged masses, since the number of regular endpoints is bounded by the corresponding all-class counts and the per-class generator bound holds even for nonregular classes. First remove high edges and pay the direct original ZZ cost as before. For every regular left endpoint $I\in X$ with $l_I=9$ and regular right endpoint $J\in Y$ with $r_J=9$, use its complete left or right generator sweep, respectively, common to all six plans. One may include sweeps even if no target is assigned there. Remove original blocks covered by these sweeps, including mixed ones. For a right sweep the cost attributed to any source class $i$ is at most $N_i N_J/(\max(l_i,2)r_J)$; dually for a left sweep. Include these as artificial weighted graph rates (now accounting for real sufficient queries). If two sweeps cover the same pair of classes, adding both costs is a valid upper bound. Their additional high-position cost is at most
\[
[Y(Y+W)+X(X+W)]/(9B)\le m^2/(9B),
\]
where $W$ here denotes the both-large region mass: the right sweeps have total endpoint mass at most Y and high source L-size at least B; the left sweeps are dual. No new ZZ edge arises since swept endpoints are in X or Y. All remaining graph edges have one of the three orientations in Section 15. Clip only the original unswept exceptional edges. All rates below are scaled by ten.

Concentrate X and Y as before. For the resulting central pair $x,y$, distinguish whether its left endpoint is swept and its right endpoint is swept.

* Neither swept: use (L) with $s=1/2$ so $u=10/(10+d)$. For $d\le8$, the same $c_d$ obey $c_d\le4u(1-u)$. At $d=9$ a present unswept central edge must have shape $(3,3)$ (the degenerate shapes have a swept regular endpoint); it cannot serve size 8 and hence has weight at most $3/4$, so $c\le5/6\le4u(1-u)$. For $d\ge10$ we have $u\le1/2$. If the central edge is absent take $c=0$. Both mixed rates here are original clipped rates, because neither relevant endpoint is swept. The square-bound proof above applies with charge $(a+b)/2$.
* Only the right endpoint swept: the central rate $c$ and mixed rate $q$ from Z into Y satisfy $c,q\le5/9$, whereas the other mixed rate is original $p=a/(\lambda r)\le1$. If $c+p+q>2$, then $p>8/9$, $q>4/9$. The formula $q\le10/(9\max(l,2))$ forces $l\le2$. The mass satisfies $N\le2a/(\lambda p)$, so the charge needed to make the new sum $c+p'+q'\le2$ is
\[
N\frac{c+p+q-2}{2-c}\le
\frac{2a}{\lambda p}\frac{p-8/9}{13/9}\le 2a/13\le a/2.
\]
If no excess exists no charge is needed. The left-only case is dual. All scaled rates are at most 1. The Section 15 triangle argument now gives the square bound with the indicated charge on the single original edge.
* Both swept: the central rate is at most $20/81$ and the two mixed rates at most $5/9$ each, so their sum is below 2. No charge is needed.

For any one of these four cases the total charge is at most $\eta/2$ because only distinct original mixed edges are charged, each by at most half its clipped numerator, and $10\sum w_e\le\eta$. The resulting graph cost is at most $(X+Y+Z+\eta/2)^2/40\le(m+\eta/2)^2/40$. If X or Y is empty, the one-sided graph bound follows directly since all rates are at most 1 after clipping. This proof integrates sweep costs rather than adding the main correction $\Delta$.

The only original exceptions still clipped have orientations and shapes described in (c). For each such right endpoint use the cheaper of the original blocks and the restricted sweep from (a); since their common weight is 1, the cost is at most $N_J\min(P_J,\sigma_J)/9$. The clipped graph had already paid $N_J P_J/10$. Pay the positive excess as $T_{\rm loc}$; dual groups are disjoint as sets of original exceptional edges. Any overlap of actual query positions with other groups only decreases the union cost. This construction provides sufficient complete plans, not just bounds on a hypothetical graph. All selection is metadata-defined before replies. The raw choice gives $T_{\rm loc}\le T_\delta$. This establishes (K).

**Numerical uniform consequence.** For $\delta/n\le1/1150$ fix B=164, let $\epsilon=20/(11\cdot1150)$, and if $m>0$ put $x=X/m,y=Y/m,r=1-x-y$. Use the original Section 15 partition for this numerical argument. In (b) divide by $n^2$ using $m^2/n^2\le1$, $m\eta/n^2\le\epsilon$, $Z/m\le r$ and $m\delta/n^2\le1/1150$; the ZZ term is $O(n)$ with fixed B. Then (G) with the improved graph and exceptional charges has coefficient bounded by
\[
H+\min\{F_1(r+5\epsilon/9),F_0(r+5\epsilon/6)\}+
\min(xy/90,J)+\min((x+y)r/90,(B-1)/(275\cdot1150)),
\]
where $F_1$ uses normalized x,y and $F_0(w)=\max((x+y)w,xy+w\max(x,y))/10$, and $H,J$ have the normalized definitions in Section 15. The replacement of the charged masses is after multiplication by $m^2/n^2$, not an assertion $\eta/m\le\epsilon$. The competing plan (D) of Section 14 has the same $f_{\rm old}$ bound as Section 15 with this $\epsilon$ and B. The exact rational dyadic certificate in the linked Python script proves the minimum of these two continuous expressions is at most $277/10000$ everywhere on the triangle. It uses fractions, upper endpoints for positive factors, lower endpoints for negative factors, positive parts for the correction brackets, and discards only boxes outside the triangle. Executed results: 25337 boxes visited, 18901 accepted, 102 excluded, maximum depth 12. In the complementary regime the refined size-nine plan from Section 11 bounds the cost by $(|A_{\rm reg}|+9d_9/2)^2/36+O(n^{5/3})\le(n-\delta)^2/36+O(n^{5/3})$. As $277/10000<(1-1/1150)^2/36$, uniform remainders give (J). This numerical improvement does not rely on (K). The inherited lower and cardinality equalities complete the proof. $\square$

**Restricted consequence.** On any sequence choose $B\to\infty$, $B=o(\sqrt n)$. If $T_{\rm loc}=o(n^2)$, (K) yields $(m+\eta/2)^2/40+o(n^2)\le(n-k/2)^2/40+o(n^2)$. In particular this holds if the remaining mixed exceptional mass products are subquadratic, without the residual-mass restriction of Section 15, or if the local generator-count criterion eliminates their excess. Positive ideal density then gives a strict upper improvement over $1/40$. These are sufficient conditions only. The inherited fixed-ideal area-ten lower family has no exceptional edges and supplies sharp worst-case leading coefficient $1/40$ in this subclass. No new unrestricted lower bound is claimed.

See the [full report](../reviews/P03-L4-local-sweeps-quadratic-charge-2026-11-28.md) and [executed exact audit](../experiments/L4-local-sweep-quadratic-audit.py). The universal coefficient remains open.

## 17. Selective exceptional charging

**Theorem 19 (selective charge and symbolic separation).** Retain the hypotheses and metadata of Theorem 18(c). For an integer $B>9$ use its partition and residual exceptional groups. Fix an integer $C\ge9$. A residual exceptional edge is called small if the opposite dimension of its endpoint in $Z$ is at most $C$: for $X\to Z$ of shape $(1,9)$ this means $l_J\le C$, and for the dual shape it means $r_I\le C$. Let $e_s$ count these small edges. Let $U$ be the total mass of distinct remaining right endpoints in $Z$, and $V$ that of distinct remaining left endpoints in $Z$ (only endpoints of nonsmall residual edges). Then
\[
\begin{split}
D_L(n;\mathrm{metadata})\le{}&
\frac{(m+\eta/2+2Ce_s)^2}{40}+H_1+\frac{m^2}{9B}
+\frac{\eta(B-1)^2}{10}\\
&+\min\left\{\frac{m(U+V)}{180},
\frac{(C+1)m^2}{720(C-1)}+\frac{m^2}{90B}\right\}.
\end{split}\tag{M}
\]
In particular, for fixed $C$, choosing $B=\max(10,\lceil n^{1/3}\rceil)$ gives
\[
D_L(n;\mathrm{metadata})\le
\frac{(n+(C-12)k/16)^2}{40}
+\frac{(C+1)m^2}{720(C-1)}+O(n^{5/3}).\tag{N}
\]
At $C=12$, for both structural side-data models and both deterministic adaptivity regimes,
\[
\boxed{\frac1{40}\le\liminf_{n\to\infty}\frac{D_L(n)}{n^2}
\le\limsup_{n\to\infty}\frac{D_L(n)}{n^2}
\le\frac{211}{7920}<\frac1{36}=\lim_{n\to\infty}\frac{C_L(n)}{n^2}},\quad L=4,5.\tag{O}
\]
The guaranteed coefficient gap is $1/880$. This is a symbolic upper bound, not an unrestricted sharpness claim.

*Proof.* Start with the genuine nonadaptive plan (K). Partition its local correction $T_{\rm loc}=T_s+T_b$ according to the above distinction. Every small $Z$ endpoint has mass at most $9C$ by Green incidence. The raw positive excess per small edge is at most $N_iN_j/90\le mC/10$, also an upper bound for its share under the local-sweep option. Therefore $T_s\le mCe_s/10$. Each exceptional edge needs distinct targets of sizes $2,3,4,6,8,9$; target sets assigned to distinct edges are disjoint. Thus $t\ge32e_s$, $k\ge32e_s$ and $\eta=h+t/2\le k-16e_s$. Since $m+\eta/2\ge m$, expanding the square proves
\[
(m+\eta/2)^2/40+T_s\le(m+\eta/2+2Ce_s)^2/40.
\]
Moreover $m+k\le n$, and
\[
m+\eta/2+2Ce_s\le n-k/2+(2C-8)e_s\le n+(C-12)k/16.\tag{P}
\]
All quantities squared here are nonnegative.

For nonsmall residual endpoints, the right-endpoint set ($r_J=9,l_J>C$) and the left-endpoint set ($l_I=9,r_I>C$) are disjoint, since $C\ge9$. Thus $U+V\le Z\le R=m-X-Y$. Put $\alpha=(C-1)/(2(C+1))=1/2-1/(C+1)$. By the per-class generator bound of Section 12, the global nonunit L-generator-class count is at most $(X+R)/2+Y/B-\alpha U$, and its R-dual at most $(Y+R)/2+X/B-\alpha V$. Indeed the ordinary half-mass contribution on the respective nonsmall endpoint set improves to $1/(C+1)$ times its mass. The global counts are also at most $m/2$. Local counts are bounded by their respective global counts. The elementary inequality
\[
[\min(P,\sigma)-0.9P]_+\le \min(P,\sigma)/10
\]
and $P_J\le X$ (dually $P_I\le Y$) now give
\[
90T_b\le
U\min(X,(X+R)/2-\alpha U)+
V\min(Y,(Y+R)/2-\alpha V)+(UY+VX)/B.\tag{Q}
\]
This uses that increasing the second argument of a minimum by a nonnegative amount increases the minimum by at most that amount. The simpler global bound gives $T_b\le m(U+V)/180$.

**Two-mass inequality.** For any nonnegative $X,Y,R,U,V$ with $X+Y+R=m$, $U+V\le R$, and $0<\alpha\le1/2$, the sum of the first two terms of (Q) is at most $m^2/(16\alpha)$. By symmetry assume $U\ge V$; $U=0$ is immediate. If $U\ge2V$, the function $f(x)=U\min(x,(x+R)/2-\alpha U)$ increases by at least $U y/2$ when $x$ increases by $y\ge0$ (both affine slopes are at least $U/2$). The second term is at most $VY\le UY/2$. Transfer $Y$ to $X$ and bound the result by
\[
U(m/2-\alpha U)\le m^2/(16\alpha)
\]
by completing the square. If $V\le U<2V$, take the convex combination of the two arguments of the first minimum with weight $2V/U-1$ on $X$. Multiplying by $U$ gives the upper bound $VX+(U-V)(R-2\alpha U)$. Adding the second term, at most $VY$, yields
\[
\begin{split}
Vm+(U-2V)R-2\alpha U(U-V)
&\le Vm+(1-2\alpha)U(U-V)-2V^2\\
&\le Vm-4\alpha V^2\le m^2/(16\alpha),
\end{split}
\]
using $R\ge U+V$, $U-2V\le0$, $U(U-V)\le2V^2$, and $1-2\alpha\ge0$. This proves the inequality, including zero masses and boundary cases. For the chosen $\alpha$ with $C\ge9$, the scalar inequality is attained at $m=4(C-1)$, $U=R=2(C+1)$, $X=m-U$, $V=Y=0$; this is only a numerical equality example, not a realizable monoid or a query lower bound.

Substitute the inequality into (Q), use $UY+VX\le m^2$, and divide by 90. The bound is
\[
T_b\le\frac{(C+1)m^2}{720(C-1)}+\frac{m^2}{90B}.
\]
Together with the alternate global bound, (K) and (P), this proves (M). Since $H_1\le m^2/B$, the total displayed threshold remainder using the quadratic bound on $T_b$ is at most $101m^2/(90B)+\eta(B-1)^2/10=O(n^{5/3})$ at the stated $B$, uniformly in the metadata. This gives (N). At $C=12$, (N) is $n^2/40+13m^2/7920+O(n^{5/3})\le211n^2/7920+O(n^{5/3})$. The inherited lower and cardinality coefficients complete (O). $\square$

**Restricted sharpness and remaining obstruction.** If the total mass $U+V=o(n)$ for the indicated choice of $B$ and a fixed $9\le C\le12$, (M) and (P) give $(n-(12-C)k/16)^2/40+o(n^2)$. Thus at $C=12$ no subquadratic assumption on the small exceptional correction is needed. At $C=9$ this bound is $(n-3k/16)^2/40+o(n^2)$, strictly below $n^2/40$ at fixed positive ideal density. The fixed-ideal area-ten lower family has no exceptional edges and gives sharp worst-case coefficient $1/40$ on the restricted class. These are sufficient, not necessary or automatically satisfied, conditions. For fixed $C$ and $k/n\to\rho$, (N) also gives the upper coefficient $(1+(C-12)\rho/16)^2/40+(C+1)(1-\rho)^2/[720(C-1)]$. The scalar equality example does not establish feasibility of simultaneous saturation of (K), the target budget and (Q). Removing this relaxation gap is a possible next step. No new lower family is claimed.

See the [full report](../reviews/P03-L4-selective-exception-charge-2026-11-28.md) and [executed supplementary exact audit](../experiments/L4-selective-exception-charge-audit.py). Theorem 19 is symbolic; the audit is not a premise of its proof.

## 18. Joint saturation and competing full-endpoint sweeps

**Theorem 20 (joint saturation and competing full-endpoint sweeps).** Under the hypotheses of Theorem 18(c), at $L=4,5$, for both structural models and deterministic adaptivity regimes,
\[
\frac1{40}\le\liminf D_L(n)/n^2\le\limsup D_L(n)/n^2
\le\frac{33}{1250}<\frac1{36}=\lim C_L(n)/n^2.
\tag{R}
\]
More precisely the upper bound is $33n^2/1250+O(n^{5/3})$. The proof consists of symbolic query-plan and mass bounds and a finite exact integer interval certificate of a continuous inequality; it does not use numerical point sampling to establish that inequality.

*Proof.* Use the all-exterior partition and integrated plan of Theorem 18(c). Let $B>9$. Take $C=9$ in the small/large distinction of Theorem 19. Thus the disjoint nonsmall endpoint sets in $Z$ have types $(l>9,r=9)$ on the right and $(l=9,r>9)$ on the left; denote their total masses by $U,V$. Put $Z_0=Z-U-V$, $R=m-X-Y$, and let $e_s$ be the number of remaining small exceptional edges. We may pay their raw excess, at most $9me_s/10$, instead of local sweeps. The sets of assigned targets for distinct original edges are disjoint. Keep the previous high-query and original ZZ allowances; these are uniform $O(n^2/B+nB^2)$.

**A graph envelope with a more precise charge.** Define
\[
G(X,Y,W)=\frac1{10}\max\{(X+Y)W,\ XY+W\max(X,Y),\
\max_{1\le d\le9}[c_dXY+W\max(X,Y,10(X+Y)/(10+d))]\},
\]
where $(c_1,\ldots,c_9)=(0,1/2,2/3,3/4,3/5,5/6,5/7,15/16,5/6)$. The integrated clipped graph of Theorem 18(c) costs at most $G(X,Y,Z+\beta)$, where $\beta=5\sum \bar w_e$ is a sufficient total mixed-edge charge (one may sum over all remaining original clipped edges). The same bound with $Z$ replaced by $Z_0$ holds for the subgraph retaining only X, Y, and the indicated Z-subset. To see this, concentrate X and Y as before. For neither endpoint swept the fractional-linear corner bound (L) at $s=1/2$ gives the displayed $d$-terms; for $d\ge10$ the term with $10/(10+d)$ is no greater than the term with $\max(X,Y)$, since this factor is at most $1/2$. If the central edge is absent, the direct bound is $(X+Y)W/10$. The one-swept and both-swept triangle estimates of Theorem 18(c) give the first two alternatives by the affine-in-central-rate argument of Section 15. Every charged original mixed edge contributes at most $5\bar w_e$ to the added mass and is charged at most once. The same reasoning applies when some Z vertices are omitted. This envelope is nondecreasing in $W$, and adding $q\ge0$ to $W$ increases it by at most $(X+Y)q/10$.

Each of the $e_s$ small exceptional edges has clipped weight $9/10$ and consumes at least 32 distinct ideal elements in its assigned targets. Every other original edge has $10\bar w_e$ at most the total size of its assigned targets: if it has a size-at-least-ten target this follows from $w_e\le1$; otherwise use the individual size-coordinate bounds of Section 14. Thus
\[
\beta\le 9e_s/2+(k-32e_s)/2=k/2-23e_s/2,\qquad e_s\le k/32.
\]
In either graph estimate the increment due to $\beta$ plus the small exceptional excess is bounded by
\[
\frac{X+Y}{10}(k/2-23e_s/2)+9me_s/10
\le k\max\{(X+Y)/20,\ 9(X+Y)/640+9m/320\}.
\tag{S}
\]
The last step maximizes an affine function of $e_s$ on $[0,k/32]$. It does not assume that the numerical maximum is realizable by a monoid.

**First plan.** Retain the integrated plan and local nonsmall residual corrections of Theorem 18(c). With $\alpha=2/5$, Theorem 19 bounds this residual, up to $m^2/(90B)$, by
\[
Q_m=\frac{U\min(X,(X+R)/2-\alpha U)+V\min(Y,(Y+R)/2-\alpha V)}{90}.
\]
Also $Q_m\le (X+Y)R/90$ and $Q_m\le m^2/576$ by the two-mass inequality. Use the graph estimate with $Z\le R$ and add (S).

**Second plan.** Start from the same integrated plan. Keep all old sweeps at the X and Y endpoints with respective dimension 9, including their actual query positions needed for detecting other targets. Keep original high and ZZ query sets. For every nonsmall right endpoint $J$ in U, replace the remaining original blocks with left endpoint in X, right endpoint J, by the cheaper of their direct queries and a full right generator sweep at J. The latter detects all targets with that canonical right endpoint (Theorem 14); queries of old X-endpoint sweeps are not deleted by this replacement. Make the dual replacement for each nonsmall left endpoint in V and its original blocks into Y. All replacements are allowed independently before replies, and cover all original targets formerly assigned to the replaced blocks. In particular this does not delete any arbitrary portion of an old generator sweep. A full new sweep may detect additional targets, which can be ignored. All six sufficient plans are preserved, and we use their weighted-average cost to choose a cheapest complete plan. Any duplicate positions only improve the union cost.

Here is a bound for the combined incoming cost at a fixed J in U. Write $X_9$ for the mass of old swept X endpoints. The retained old left-sweep positions into J cost at most $N_J X_9/81$ (both relevant dimensions are 9). Direct weighted queries of the remaining original X blocks cost at most $N_J(X-X_9)/9$. The full right sweep costs at most $N_J\sigma_L/9$, with $\sigma_L$ the global generator L-class count. Thus the cheaper weighted alternative, including retained old sweep positions, costs at most
\[
\frac{N_J}{9}\left[X_9/9+\min(X-X_9,\sigma_L)\right]
\le \frac{N_J}{9}\min(X,(X+8\sigma_L)/9).
\tag{T}
\]
For the last inequality maximize the bracket over $0\le X_9\le X$: if $\sigma_L\ge X$ the bound is X, and otherwise the maximum is attained at $X_9=X-\sigma_L$. This can be implemented as a common full sweep versus weighted direct costs across the six plans; one takes the smaller weighted estimate, then chooses the cheapest complete sufficient plan. The actual choice uses metadata, not replies. The per-class generator count bound gives $\sigma_L\le (X+R)/2-\alpha U+Y/B$. Its dual is $\sigma_R\le(Y+R)/2-\alpha V+X/B$. Summing (T) and the dual gives, up to $O(m^2/B)$, the cost
\[
I_m=\frac{U\min(X,(X+8[(X+R)/2-\alpha U])/9)
+V\min(Y,(Y+8[(Y+R)/2-\alpha V])/9)}9 .
\]
These terms include all costs of the new full sweeps when chosen, even their positions within Z, and keep the old X-to-U and V-to-Y sweep contributions. Therefore no uncontrolled new ZZ cost is omitted.

After this replacement, bound the retained graph on X, Y, $Z_0$ by $G(X,Y,Z_0+\beta)$. The only other remaining old graph positions to account for are U-to-Y and X-to-V. Their total cost is at most $H_m=(UY+VX)/10$ since their relevant opposite dimension is at least 10; original weighted edges have rate at most $1/10$ there, and the old artificial sweeps have rate at most $1/90$. Alternatively, for an original edge out of a class in U, $N_i/l_i\le9$ by Green incidence, so its weighted query count is at most $9m w_e$; dually for edges into V. Their total over distinct original edges is at most $9m\sum w_e\le9mk/10$. The remaining old artificial sweep positions in these two regions cost at most $H_m/9$. Thus the total is at most
\[
\min(H_m,9mk/10+H_m/9).
\]
All other previously paid high/ZZ positions are retained; overlap is harmless. The remaining small exceptional excess is handled by (S) as before. This proves the second sufficient weighted bound using $Z_0\le R-U-V$.

**Common normalized optimization.** For $m>0$ put $(x,y,u,v)=(X,Y,U,V)/m$, $r=1-x-y$, $\zeta=k/m$. Then $x,y,u,v\ge0$ and $x+y+u+v\le1$. Define
\[
\begin{aligned}
s_L&=(1-y)/2-2u/5,&s_R&=(1-x)/2-2v/5,\\
q&=[u\min(x,s_L)+v\min(y,s_R)]/90,\\
i&=[u\min(x,(x+8s_L)/9)+v\min(y,(y+8s_R)/9)]/9,\\
h&=(uy+vx)/10,\\
b&=\max((x+y)/20,\ 9(x+y)/640+9/320),\\
A_0&=G(x,y,r)+\min(q,(x+y)r/90,1/576),\\
B_0&=G(x,y,r-u-v)+i .
\end{aligned}
\]
Here $G$ uses the normalized arguments in the same formula as above. Since $m+k\le n$, the two plan bounds divided by $n^2$, up to the uniform $O(n^2/B+nB^2)/n^2$, are at most the respective functions
\[
A=\frac{A_0+b\zeta}{(1+\zeta)^2},
\qquad B'=\frac{B_0+b\zeta+\min(h,9\zeta/10+h/9)}{(1+\zeta)^2}.
\tag{U}
\]
All terms here are nonnegative; $m=0$ needs no unknown queries. The notation $B'$ is a plan coefficient, not the dimensional cutoff $B$.

**Exact continuous certificate.** The linked C++ program proves $\min(A,B')\le33/1250$ everywhere on the closed mass simplex and for every real $\zeta\ge0$. The density is eliminated analytically: for fixed masses put $a=\min(A_0,B_0+h)$ and $d=B_0+h/9$. The numerator of $\min(A,B')$ is
\[
\min(a+b\zeta,d+(b+9/10)\zeta).
\]
If $d\ge a$, the first line is smaller throughout. Otherwise they meet at $\zeta_0=(a-d)/(9/10)$, the second line being smaller below this value. On each relevant interval, subtract $(33/1250)(1+\zeta)^2$ from the corresponding affine function. The result is concave quadratic, so it suffices to check its endpoints and its vertex if inside the interval; the infinite interval needs only its finite endpoint and any vertex. This proves the density check symbolically, including $\zeta=0$ and arbitrary finite positive $\zeta$.

The program covers the remaining four mass coordinates with closed integer-grid boxes of denominator $2^{20}$, using the symmetry $(x,y,u,v)\mapsto(y,x,v,u)$ to retain $x\ge y$. Tightening a box by the simplex and symmetry constraints never removes a feasible point. In each box bound the graph envelopes by upper factors and bound $r,r-u-v$ by subtracting lower factors. For each term of $q$ and $i$ use the smaller of the direct linear-product upper bound and the maximum of its concave quadratic branch over the relevant mass interval, with other coefficients replaced by upper bounds. The latter maximum is at the clipped vertex or an endpoint. For instance if integer grid coordinates are used, the q branch numerator before division by $900D^2$ is $5(D-y_{\rm low})u-4u^2$; the i branch before division by $405D^2$ is $5(x_{\rm high}+4(D-y_{\rm low}))u-16u^2$. All scalar upper bounds are rounded *up* to integer multiples of $10^{-9}$. Maxima, minima and additions preserve upper bounds. With the resulting rounded-up intercepts and slopes, the density check is exact by integer cross multiplication; no square roots, division with downward error in upper bounds, or floating point enter comparisons. The code uses signed 128-bit integers for products (the fixed constants make intermediate magnitudes less than $10^{30}$). Accepted boxes are certified for every feasible mass point and every density. Otherwise bisect a longest interval, including the boundary in both children; failure at grid resolution terminates with nonzero status.

The executed cover has 26,154,803 visited boxes, 13,077,402 accepted leaves, zero excluded leaves after constraint tightening, and maximum binary depth 40; the tree identity $V=2L-1$ was checked. The executable returned PASS. This is an exact finite covering proof of the relaxed continuous inequality, conditional on the preceding symbolic plan inequalities. It is not enumeration of monoids or sampling of the continuous domain.

Choose $B=\max(10,\lceil n^{1/3}\rceil)$. Then all remainders are uniformly $O(n^{5/3})$. The inherited lower and cardinality bounds complete (R). $\square$

**Remaining obstruction of the relaxation.** This two-plan envelope cannot itself establish $1/40$. Take the purely numerical admissible point $x=11/40,y=9/40,u=7/25,v=11/50,\zeta=1/200$ (so $r=u+v=1/2$). Direct rational substitution in (U) gives $A=306217/11635488$ and $B'=302873/11635488$, both greater than $1/40$. This is an explicit failure of the desired strengthened inequality for our upper-bound relaxation, not a monoid construction or a decision lower bound. Further progress must use additional constraints, tighter plan costs, or new arithmetic information. The inherited area-ten family remains the only lower coefficient asserted here. The guaranteed gap to the cardinality coefficient is now $31/22500$, excluding $49.6\%$ of the original interval between $1/40$ and $1/36$. The exact unrestricted decision coefficient and historical priority remain open.

See the [report and evidence correction](../reviews/P03-L4-joint-saturation-two-plans-2026-11-28.md) and [executed exact certificate](../experiments/L4-joint-saturation-certificate.cpp).

## 19. Four-edge coexistence and disjoint target budgets

**Theorem 21 (four-edge coexistence and disjoint target budgets).** For $L=4,5$:
(a) Four canonical edges of types $X\to U$, $V\to Y$ (exceptional), and $U\to Y$, $X\to V$ (opposite) can coexist in genuine associative monoids with E-free exterior. There is even a pair of labelled monoids of order 931 with all reduced and stronger side data identical, including the specified additional generating statistics, with these four canonical edges in both tables and opposite emptiness verdicts. All four edges serve actual first-entry witnesses in both tables. Thus coexistence alone cannot be ruled out by associativity, Green relations or the supplied statistics.
(b) The deterministic decision coefficient, in both adaptivity regimes and both structural models, satisfies
\[
1/40\le\liminf D_L(n)/n^2\le\limsup D_L(n)/n^2
\le261/10000<1/36.
\tag{V}
\]
The upper bound is $261n^2/10000+O(n^{5/3})$. Part (a) is not a new asymptotic lower bound, and neither part settles the sharp coefficient.

*Proof of (a).* Take the cyclic group $G=C_3$, zero 0 (distinct from the group identity), and four disjoint rectangular bands $X,U,V,Y$ of respective dimensions $(1,12),(10,9),(9,10),(12,1)$; write $B_i=[l_i]\times[r_i]$ with product $(a,b)(c,d)=(a,d)$ within a band. Use zero-based row and column indices. Units act trivially except that right multiplication by the group generator cyclically shifts the columns of X in disjoint triples and left multiplication cyclically shifts the rows of Y in disjoint triples. Let $K$ consist of zero and distinct labelled null layers $C$ of dimensions $(s,t)$ associated with an ordered pair of distinct bands $(i,j)$, where $s\le l_i,t\le r_j$. Products of any two elements of K are zero. Units act trivially on K. A left band element $(a,b)\in B_h$ acts on a layer element $(p,q)\in C$ by $(a\bmod s,q)$ if $h=i$, and zero otherwise; a right band element $(c,d)\in B_h$ acts by $(p,d\bmod t)$ if $h=j$, and zero otherwise. Zero is absorbing.

For each distinct ordered pair $(i,j)$ choose an array $W_{ij}$ of layer labels attached to that pair or zero. Its indices are the column of $B_i$ and row of $B_j$, modulo the unit orbits (column triples for X, row triples for Y). A cross-band product $(a,b)\in B_i,(c,d)\in B_j$ is zero if the corresponding array entry is zero and otherwise $(a\bmod s,d\bmod t)$ in its designated layer C. The arrays are independent, and every layer to be present can be allocated one distinct array position provided there are enough slots.

Here only the four ordered pairs $XU,VY,UY,XV$ receive layers; all other arrays are zero. Verify associativity as follows. For three band elements in one band use the rectangular law. When two consecutive elements are in the same band, their product retains the first row and last column; the other bracketing either uses the matching left or right layer action and gives exactly the same layer and coordinates, or is zero in both. If neither consecutive pair is from the same band, a nonzero cross product in either bracketing is a layer with right support equal to the middle band, or left support equal to the middle band, respectively. The remaining distinct band annihilates that layer. Both bracketings are zero, even if first and last bands coincide. With one K factor, two successive actions on one side agree with the rectangular product when their bands coincide with the appropriate support, and otherwise both are zero. Left and right actions commute, including their zero cases. With two K factors both bracketings give zero. Units act associatively on each band because the two cyclic actions are permutations of the appropriate coordinate and commute with the other side. When a unit lies between band elements, array values are invariant under the indicated orbit shifts; the output layer coordinates depend only on the outer row and column. When a unit is at the outside of a cross product it acts trivially on the layer and cannot change the output coordinates: the only shifted outer row would be in Y, which has no outgoing layer, or outer column in X, which has no incoming layer. The same invariances verify unit compatibility with the layer actions (the shifted row/column is never a supported action on a layer). The group law and trivial actions on K handle remaining cases. This proves associativity and the group identity is a two-sided identity.

All exterior bands are regular and their Green dimensions are exactly the given dimensions. Their principal ideals contain no other exterior band, because products with other bands enter K, while units only permute band coordinates. All layer elements are nonregular, since $cMc=\{0\}$; each layer is one J-class, and its L-classes are columns and R-classes rows, by the surjective actions of its two support bands. For $c\in C$ the nonunit left point stabilizers are precisely those members of $B_i$ with row congruent to the row of c, and the right stabilizers precisely the members of $B_j$ with the appropriate column. Thus the least stabilizer J-classes are $B_i,B_j$, and these are the canonical endpoints independently of the arrays. Every layer has first-entry witnesses exactly when its label occurs in its array. It survives both direct presence pretests: all known products involving K remain in the same layer or are zero, so no first entry from strictly higher classes with a K factor occurs; any appearance of a layer in the principal right ideal of an exterior element is already obtained by that element's action on some element of that layer, and dually for principal left ideals. Both stabilizers have exterior nonunits and no K element. In particular a layer need not be present in order to survive the structural pretests. All exterior elements are dispensable: the group of order three supplies nonself factorizations of all its elements, the degenerate bands have cyclic unit actions moving every element, and in a rectangular band with both dimensions at least two every element is a product of two other band elements. Zero is also dispensable (for example use a cross product in $YX$). An absent nonsingleton layer is internally dispensable element-by-element since other elements in the layer can be moved to it by the exterior actions. A singleton layer is indispensable exactly when absent. This also follows from Lemma 1's nonself factorization characterization.

For each of $XU$ and $VY$ put two layers of each size in $\{2,3,4,6,8,9\}$, of shape $(1,s)$ and $(s,1)$ respectively. For $UY$ and $XV$ put two layers of size 10, of shape $(10,1)$ and $(1,10)$. In table A make the first copy of every size present, and in B the second, by assigning distinct array positions to each selected layer and setting other slots to zero. There are enough slots: 40 in $XU$ and $VY$, 36 in $UY$, and 36 in $XV$. The order is $3+12+90+90+12+1+168=376$. At cutoff $B=11$, X and Y are respectively in the X and Y regions and U,V in Z, with $l_U=10,r_U=9,l_V=9,r_V=10$. Both exceptional edges have all six sizes and the opposite edges serve size 10; all are surviving canonical edges. The two tables share the quotient, K-factor products, principal ideals, unit actions, regularity and idempotence data. Any changed product has factors in different bands; no proper principal ideal contains both, so all proper principal-ideal tables coincide. The principal ideals do not depend on array entries because every possible layer output already lies in the corresponding known ideal through the layer actions. The two tables also have equal ordinary generating polynomials and equal inclusion-minimal generating polynomials by the following factorization.

Exterior generation depends only on the quotient: units must be generated from unit letters, and each band from letters of that band with units acting; products that enter K cannot return to the exterior. Thus the same exterior generating subsets suffice in all arrays. Once exterior generation is achieved, a present layer is generated in full, whereas an absent layer needs at least one generator in it, which then generates the entire layer via the known actions. Zero is obtained from exterior cross products. If the exterior generating polynomial is $F(w)$ and the exterior inclusion-minimal generating polynomial is $H_{\rm out}(w)$, the full polynomials are respectively
\[
F(w)(1+w)^{1+\sum_{\rm present}|C|}\prod_{\rm absent}[(1+w)^{|C|}-1],
\quad
H_{\rm out}(w)\prod_{\rm absent}|C|w .
\]
This follows from the independence of the exterior requirement and each absent-layer nonemptiness requirement; present layers and zero are optional for ordinary generation and never required in inclusion-minimal sets. In the first pair the present and absent size multisets are identical, hence these polynomials agree.

To make emptiness genuinely ambiguous, enlarge Y to dimensions $(21,1)$ and append to $UY$ the two disjoint lists
\[
P=1^5,3^{36},8^{20},\qquad Q=2^{26},4^8,6^{18},9^9
\]
where exponents denote multiplicities, not powers of a layer size. These are layers of shapes $(s,1)$. In A make P present and Q absent, and in B Q present and P absent, retaining the copy exchanges for all original layers. There are now $9\cdot7=63$ slots in $UY$, and exactly 62 are needed in each table. The other arrays have enough slots as before. The lists have equal length 61, mass 273 and product $2^{60}3^{36}$, and
\[
\prod_{s\in P}\frac{(1+w)^s-1}{w}
\equiv
\prod_{s\in Q}\frac{(1+w)^s-1}{w}\pmod {w^6}.
\]
This last equality is the Section 9 collision and can also be verified by the exact recurrence of multiplying binomial-coefficient vectors through degree 5. Consequently both tables have the same rank, counts $g_r,\ldots,g_{r+5}$ and full inclusion-minimal generating polynomial, even though the ordinary polynomials need not agree at higher orders. Both have the same stronger structural side data as above. Now the order is $376+9+546=931$, the ideal size is 715, and A has no indispensable element whereas B has exactly the five absent singleton layers. This is a concrete counterexample to forbidding four-edge coexistence even on opposite-decision compatible promises. It is NOT a counterexample to the conjectured $1/40$ coefficient, and does not realize simultaneous saturation of the previous numerical envelope: its particular dimensions, density and unit orbits substantially restrict query costs. No stronger asymptotic lower bound is claimed.

*Proof of (b).* Retain Theorem 20's actual two sufficient plans, cutoff B, $C=9$, and notation, including $G,A_0,B_0,b,h,x,y,u,v,\zeta$ of (U). The improvement is an allocation bound, not a new choice that depends on oracle replies.

Let $k_o$ be the sum of sizes of the distinct selected surviving targets assigned to the remaining ORIGINAL edges $U\to Y$ and $X\to V$ in the second plan, excluding artificial sweep positions and blocks already replaced by old sweeps or paid high/ZZ allowances. These target sets are disjoint from each other, from the original mixed edges retained in the graph on $X,Y,Z_0$, and from the small exceptional edges of Theorem 20. The latter lie at Z endpoints of opposite dimension at most 9, so cannot be at U or V; in particular their targets are not counted in $k_o$. The canonical edge assignment is unique, which is essential. We may charge the first plan exactly as before. In the second plan, the mixed graph charge $\beta$ uses only the original mixed edges on $Z_0$ (overcounting by including other non-opposite edges is harmless). Every other original edge has $10\bar w_e$ at most its assigned target mass, and each of the $e_s$ small exceptional edges costs at least 32 assigned elements for clipped weight $9/10$. Hence
\[
\beta\le(k-k_o)/2-23e_s/2,\quad e_s\le(k-k_o)/32.
\]
Exactly the affine argument (S), but with $k-k_o$ rather than k, bounds the graph mass increment and small exceptional excess by
\[
(k-k_o)\max\{(X+Y)/20,\ 9(X+Y)/640+9m/320\}.
\tag{W}
\]
No budget is counted twice for those components of the second plan.

For an original opposite edge $i\to j$ in $U\to Y$, its direct weighted block cost is $w_e(N_i/l_i)(N_j/r_j)\le9Yw_e$, since $r_i=9$ and $N_i\le l_ir_i$. Dually an original $X\to V$ costs at most $9Xw_e$. Summation and $10\sum_o w_e\le k_o$ give
\[
Q_o\le(9/10)\max(X,Y) k_o.
\]
Retained artificial old sweeps in these directions cost at most $H_m/9$ as in Section 18, and the entire opposite contribution is at most $H_m=(UY+VX)/10$ as well. Thus the normalized second plan coefficient before optimizing this partition of the target budget is at most
\[
\frac{B_0+b(\zeta-\lambda)+\min(h,c\lambda+h/9)}
{(1+\zeta)^2},\qquad
\lambda=k_o/m\in[0,\zeta],\quad c=(9/10)\max(x,y).
\tag{X}
\]
Use $m+k\le n$ as in Theorem 20; all omitted allowances are uniformly $O(n^2/B+nB^2)$. The graph envelope and the full endpoint sweep bound I of Theorem 20 have not been changed, and all actual query sets remain sufficient.

For fixed masses and $\zeta\ge0$, maximize the numerator of (X) over the allowed $\lambda$. When $c\le b$ the function is nonincreasing in $\lambda$, so take zero. When $c>b$ it increases up to $\lambda_0=8h/(9c)$ and decreases thereafter; choose $\min(\lambda_0,\zeta)$. Hence the coefficient of the second plan is bounded by
\[
\widetilde B=\frac{B_0+b\zeta+h/9+(c-b)_+\min(\zeta,8h/(9c))}
{(1+\zeta)^2}.
\tag{Y}
\]
For $c=0$, use zero for the last term (then $h=0$). This is a relaxation of the actual budget allocation, but is pointwise no larger than the old second-plan estimate B' of (U): $b(\zeta-\lambda)\le b\zeta$, $c\lambda\le(9/10)\zeta$, and the cap h is unchanged. Thus the improvement follows from tracking a disjoint budget even without additional restrictions on admissible mass distributions. The first plan coefficient A is unchanged.

**Exact certificate.** We certify $\min(A,\widetilde B)\le261/10000$ for the whole simplex and every $\zeta\ge0$. If $c\le b$, the smaller numerator is $\min(A_0,B_0+h/9)+b\zeta$. Otherwise it is
\[
\min(a+b\zeta,d+c\zeta),\quad
d=B_0+h/9,\quad a=\min(A_0,d+(c-b)8h/(9c)).
\]
The density is eliminated using the two concave-quadratic tests of Theorem 20 with slope difference $c-b$ instead of $9/10$. If $d\ge a$, only the first line matters; otherwise use the intersection $(a-d)/(c-b)$ and check endpoints and any applicable vertex, exactly. On each integer-grid box of the four mass variables, upper-bound $A_0,B_0,b,h,c$ by the same nonnegative factor and clipped quadratic maxima as in the preceding certificate, with $c$ bounded using the largest upper X/Y coordinate. Round each coefficient upwards in units of $10^{-9}$. The maximization in (X) is monotone in each of these five coefficients: $b$ multiplies a nonnegative $\zeta-\lambda$, $c$ multiplies nonnegative $\lambda$, and h occurs in both arguments of a monotone minimum. Consequently evaluating its maximized form with all upper coefficients is valid, even when the case $c\le b$ changes. The piecewise-linear intercept is rounded upward once more. Apply the exact density test to those upper affine lines and the upper first-plan line. This is a continuous covering, not inference from grid point samples. The linked executed certificate uses 128-bit signed integer cross products and the same closed-box simplex tightening and longest-side bisection as Section 18. It checked 60,788,289 boxes, with 30,394,145 accepted leaves, no excluded leaves after tightening, maximum depth 41, and returned PASS; the binary tree identity was asserted. Intermediate magnitudes remain below $10^{30}$. All feasible masses and all densities are covered. Choosing $B=\max(10,\lceil n^{1/3}\rceil)$ yields the asserted uniform remainder. The inherited lower coefficient and cardinality theorem complete (V). $\square$

**What is still open.** At the numerical obstruction of Theorem 20, the first estimate remains $306217/11635488$ but $\widetilde B=8227/363609<1/40$; this particular obstruction disappears. A different admissible numerical point $x=7/25,y=11/50,u=13/50,v=6/25,\zeta=1/50$ gives $A=390221/14981760$ and $\widetilde B=5971/234090$, both larger than $1/40$. This is a failure of the sufficient relaxed inequality, not a monoid lower bound. The new guaranteed gap to the counting coefficient is $151/90000$, eliminating $151/250=60.4\%$ of the original interval. The four-band construction refutes simple coexistence exclusion, but it does not certify feasibility of these mass points with saturated costs. A next step is to retain the actual unit-orbit and generator-class compression for exceptional blocks jointly with the original opposite-edge costs, and test whether simultaneous saturation of those stronger bounds is structurally possible.

See the [detailed report](../reviews/P03-L4-four-edge-coexistence-disjoint-budget-2026-11-28.md), [executed construction audit](../experiments/L4-four-edge-coexistence-audit.cpp) and [executed continuous certificate](../experiments/L4-disjoint-budget-certificate.cpp).

## 20. Grouped exits and higher-generator cost

**Theorem 22 (grouped exits and higher-generator cost).** Retain the model, notation and hypotheses of Theorems 18–21, at $L=4,5$.

(a) Assume E-free exterior. Fix a canonical right endpoint $J$ and a collection $\mathcal I$ of regular exterior nonunit J-classes with singleton L-classes, each of cardinality at least two. Put $P=\sum_{I\in\mathcal I}N_I$ and $q=N_J/r_J$. Let $S$ be the quotient-computable exterior generating set from Section 12, containing the units and meeting at most $N_i/\max(2,l_i)$ nonunit L-classes in each exterior J-class $i$. Let $H$ be the number of nonunit L-classes met by $S$ outside $\bigcup\mathcal I$ in the union of the strict upper sets of the classes in $\mathcal I$ (count each class once). All surviving targets whose assigned pair is $(I,J)$ for $I\in\mathcal I$ can simultaneously be resolved nonadaptively at cost at most
\[
q\min\{P,(P+H)/2\}.
\tag{Z}
\]
The dual holds for a fixed left endpoint and singleton R-classes. In particular $H\le4P/5$ suffices for a saving of at least one tenth of the raw block cost. This is a sufficient compression condition, not an assertion that it always holds.

(b) For both structural side-data models and both deterministic adaptivity regimes,
\[
1/40\le\liminf D_L(n)/n^2\le\limsup D_L(n)/n^2
\le129/5000<1/36=\lim C_L(n)/n^2.
\tag{AA}
\]
The upper bound has a uniform additive $O(n^{5/3})$ remainder. The unrestricted sharp coefficient remains open.

*Proof of (a).* Each regular class with singleton L-classes is a right-zero band: for any two elements $a,b$ in it, $ab=b$. The finite Green incidence and stability proof is as in the degenerate-block report [linked below]. Every $x\in I$ has a nonself factorization $x=uv$ with both factors exterior, because the exterior is E-free and K is an ideal. Necessarily $J_v>I$: if $J_v=I$, stability gives $v\mathrel{\mathcal L}x$, hence $v=x$. Fix $e\in I$ distinct from $x$. As $euv=ex=x$, ideal monotonicity gives $eu\in I$. If $eu\ne x$, take $a=eu,t_0=v$; if $eu=x$, take $a=e,t_0=u$. In the latter case $J_u>I$ because $u\in I$ would imply $eu=u\ne x$. Thus in both cases $x=at_0$, $a\in I$, $a\ne x$, $J_{t_0}>I$.

Represent $t_0$ by a positive word over $S$. All its letters have ambient J-class at least $J_{t_0}$ by ideal monotonicity. Starting from $a$, multiply the letters in order on the right. Every intermediate prefix product lies in $I$, because it is below the starting class I and above the final class I. At the first step that reaches x, the preceding element $a'$ differs from x. Thus
\[
x=a't,\qquad a'\in I,\ a'\ne x,\ t\in S,\ J_t>I .
\]
The factor choices are computable by scanning the exterior quotient; products resulting outside K are known exactly. No unknown query is needed.

Write $A=\bigcup\mathcal I$, and let Y be one representative per R-class of J. Consider vertices $(x,y)\in A\times Y$. For each x choose the factorization just proved. Inspect the known quotient of $ty$:

* If $ty$ lies outside K and belongs to J, send the vertex to $(a',\operatorname{rep}_{\mathcal R}(ty))$ within the group. Its product has the same J-class by associativity and the L/R-class-pair identity.
* If $ty$ lies outside K strictly below J, discard the vertex. For every surviving target C of the group, if $xy=a'(ty)\in C$, this would be a first-entry witness with an exterior right factor strictly below its canonical right class J. The witness-transport and right localization argument of the degenerate-block report forces that factor's J-class to be at least J, a contradiction. This argument depends on the common right endpoint, not the original left endpoint.
* If $ty\in K$ and $t\in A$, send the vertex to $(t,y)$ inside the group. If $xy\in C$ for any surviving target C of the group, then $ty\in C$: it cannot be below/incomparable by ideal monotonicity, and if strictly above C the supplied K-factor product $a'(ty)$ would have already certified presence by the first-entry pretest. Thus the transition preserves witness presence in the forward direction. It need not preserve all product labels or all product classes.
* If $ty\in K$ and $t\notin A$, use the same forward implication, but terminate at an external exit query $(\operatorname{rep}_{\mathcal L}(t),y)$. A unit cannot give a K exit. All such t have J-class in the indicated strict upper sets and belong to S; there are at most $Hq$ distinct exits, using one representative per L-class met by S.

The first type of internal step changes its first coordinate to $a'\ne x$; the third changes it to the strictly higher t. Hence no self-loop exists. This functional graph has terminal discards, external exits or directed cycles of length at least two. Query all distinct external exits and one vertex from each cycle. A witness propagates forward for its target along the graph; it cannot reach a discard, and at a cycle it propagates to the queried representative. Conversely every queried product in a surviving target C is a genuine first-entry witness (both factors exterior), even if that vertex was not originally assigned C. This proves simultaneous sufficiency. If e is the distinct exit count and f the number of vertices terminating immediately at external exits, then $e\le f$ and the cycles use at most $Pq-f$ vertices. The query cost is at most
\[
e+(Pq-f)/2\le(Pq+e)/2\le(P+H)q/2.
\]
The raw group plan costs $Pq$. Choose the cheaper complete plan before replies, proving (Z). The restriction to at least two elements is essential to this proof; singleton J-classes are not silently assumed to satisfy it. The dual follows by reversing multiplication.

*Proof of (b).* Retain the actual two-plan architecture of Theorem 21, including the disjoint target budget, cutoff $B>9$, small/large split $C=9$, and normalized quantities of Section 19. In the all-exterior partition, every regular left endpoint in X with $l=1$ has $r\ge B$, so its size is $r\ge2$; the dual holds in Y. Thus all groups to which (Z) will be applied satisfy the size restriction.

Write
\[
S_L=(X+R)/2-2U/5+Y/B,\qquad S_R=(Y+R)/2-2V/5+X/B
\]
for the previous global upper bounds on the respective generator-class counts. If a group of degenerate left endpoints in X has mass P, its external generator count is at most $S_L-P/2$: apply the per-J-class generator bound to the classes outside the group, subtracting their half-mass allowances for the group. This subtraction is of an *upper-bound allowance*, not a claim that the actual generating set meets $P/2$ classes inside the group. In particular $S_L-P/2\ge0$. The strict-upper-set restriction can only reduce H. By (Z), its query cost is at most
\[
q\min(P,P/4+S_L/2).
\tag{AB}
\]
Use the dual estimate on groups of right endpoints in Y.

**First plan.** For each nonsmall right endpoint $J\in U$, group all its remaining exceptional edges (shape $(1,9)$); thus $q=N_J/9$ and $P\le X$. Replace their query sets by the grouped plan if cheaper; keep all previously required old sweeps and other query positions. The clipped graph had paid $q(9/10)P$ for these original edges. The excess to pay is at most
\[
q[\min(P,P/4+S_L/2)-9P/10]_+
\le \frac q{10}\min(X,2S_L/3).
\]
Indeed the expression inside the positive part is the smaller of $P/10$ and $S_L/2-13P/20$; the two affine functions meet at $P=2S_L/3$. Their minimum is never greater than $S_L/15$, and it is also at most $X/10$. The dual estimate applies to nonsmall left endpoints in V. Keep the raw small-exception cost and refined graph budget (S) of Theorem 20. Summing yields the new first-plan correction
\[
Q'_m=[U\min(X,2[(X+R)/2-2U/5]/3)+
 V\min(Y,2[(Y+R)/2-2V/5]/3)]/90
\]
up to $O(m^2/B)$ from the displayed high-dimension terms. Also retain the old caps $(X+Y)R/90$ and $m^2/576$, since the new correction is pointwise no larger than the old one. No cost of the grouped external exits is omitted: it is part of (AB), and overlap with other queries is an overcount, not an undercount.

**Second plan.** For each $J\in U$, group *all* its remaining original X-to-J blocks with $l=1$ which occur in any of the six plans; let their total source mass be P. Use (AB) as a common sufficient query set for these blocks. Other remaining original X-to-J blocks have $l\ge2$ and hence weighted direct cost at most $q(X-P)/2$ together with the retained positions of old left sweeps at $l=9$ endpoints: each such swept class contributes at most $qN_i/9$, and no original block replaced by such a sweep needs to be counted a second time. Classes with no requested positions contribute zero. Old sweeps remain in the plan even when their positions overlap the grouped plan. It follows that the combined cost attributed to the incoming group at J is at most
\[
q[X/2+\min(P/2,S_L/2-P/4)]\le q[X/2+S_L/3].
\]
The two affine branches of the minimum intersect at $P=2S_L/3$, giving the bound for every feasible P. Compete with the previous complete incoming alternatives (T) of Theorem 20 and the raw cap qX. Each alternative keeps all the old sweep positions and detects every replaced target; choosing the minimum weighted cost before replies, followed by choosing the cheapest of the six complete plans, is valid. The grouped option can cover targets outside the original edge group, but all its queries are charged and these additional detections may be ignored. The dual construction replaces the outgoing original blocks from each endpoint in V into Y. Thus the new incoming/outgoing bound is, up to $O(m^2/B)$,
\[
I'_m=\frac{U\min(X,(X+8s_{Lm})/9,X/2+s_{Lm}/3)
+V\min(Y,(Y+8s_{Rm})/9,Y/2+s_{Rm}/3)}9,
\]
where $s_{Lm}=(X+R)/2-2U/5$ and $s_{Rm}=(Y+R)/2-2V/5$. Keeping the actual graph on $X,Y,Z_0$ and opposite contributions exactly as in Theorem 21 is valid; all new query positions, including exits into other regions, are fully charged in the group costs. The accounting of the disjoint budget $k_o$ remains valid: it refers to original target assignments, not to the coordinates of additional exit queries. In particular the other graph charge and the small-exception increment still use at most $k-k_o$ of target mass. The original opposite edges remain paid for, even if additional exit positions happen to cover some of them. Thus there is no assumed independence of actual oracle positions.

**Normalized envelope and certificate.** Use the variables of Section 19, $x,y,u,v,\zeta,r,s_L,s_R,h,b,c$ (lowercase $s_L,s_R$ are normalized bounds without the $1/B$ terms). Replace q and i in the two-plan formulas by
\[
q'=[u\min(x,2s_L/3)+v\min(y,2s_R/3)]/90,
\qquad
i'=[u\min(x,(x+8s_L)/9,x/2+s_L/3)+v\min(y,(y+8s_R)/9,y/2+s_R/3)]/9.
\]
Set
\[
A'_0=G(x,y,r)+\min(q',(x+y)r/90,1/576),\quad
B'_0=G(x,y,r-u-v)+i'.
\]
The two sufficient normalized bounds are
\[
A'=(A'_0+b\zeta)/(1+\zeta)^2,\qquad
B''=[B'_0+b\zeta+h/9+(c-b)_+\min(\zeta,8h/(9c))]/(1+\zeta)^2,
\]
with the last term zero when $c=0$. These follow exactly by the disjoint allocation maximization of (X)–(Y), with the new intercepts. All relevant terms are nonnegative and each bound is pointwise no larger than its predecessor.

The linked exact C++ interval certificate proves $\min(A',B'')\le129/5000$ over the entire closed mass simplex and every $\zeta\ge0$. It retains the density elimination, upper rounding in units $10^{-9}$, symmetry and box tightening of the previous certificate. The changed q branch numerator at grid denominator D is $[5(D-y_{\rm low})u-4u^2]$ with denominator $1350D^2$ (instead of $900D^2$); the additional i branch numerator is $[15x_{\rm high}+5(D-y_{\rm low})-4u]u$ with denominator $270D^2$. The concave quadratic maxima over the interval of u are computed exactly as before, and dually for v. Taking the smaller upper bound for the additional branch preserves validity. Density tests apply to the upward-rounded intercepts and slopes using the monotonicity argument in Theorem 21. Executed cover: 19,305,191 visited boxes, 9,652,596 accepted leaves, zero excluded after tightening, maximum depth 36, PASS. The proof is a finite continuous covering with exact cross multiplication, not numerical point sampling. Choosing $B=\max(10,\lceil n^{1/3}\rceil)$ controls all omitted allowances by uniform $O(n^2/B+nB^2)=O(n^{5/3})$. The inherited lower and cardinality coefficients yield (AA). $\square$

**Conditional consequences and obstruction.** Formula (Z) supplies an explicit structural alternative: enough internal transitions and shared exits, or a sufficiently large pool of higher generator classes outside the group. It does not prove that the latter pool always consumes enough exterior mass for the unrestricted sharp coefficient. If every nonsmall residual group of (K) satisfies $H\le4P/5$ (and dually), then grouped compression removes their excess entirely. At $C=12$ the small-exception absorption of Theorem 19 then gives the sharp restricted upper bound $n^2/40+O(n^{5/3})$ without any subquadratic hypothesis on nonsmall endpoint mass; the existing area-ten lower family belongs vacuously to this subclass. This is a sufficient condition on the sequence of metadata and chosen groups, not a claim of automatic satisfaction. The construction audit below tests genuine grouped transitions and shared higher-generator exits, with and without moving units.

The new continuous relaxation still does not prove $1/40$. At the admissible numerical point $x=39/100,y=11/100,u=41/100,v=9/100,\zeta=1/50$, exact substitution gives $A'=5759971/224726400$ and $B''=71419/2809080$, both greater than $1/40$. No realization of simultaneous saturation by a monoid is asserted. This is not a lower-bound family. The guaranteed separation from counting is $89/45000$, or $89/125=71.2\%$ of the original interval. No new asymptotic lower coefficient or external novelty verdict.

See the [degenerate-block report](../reviews/P03-L4-decision-degenerate-blocks-2026-11-24.md), [new detailed report](../reviews/P03-L4-grouped-exit-budget-2026-11-28.md), [executed grouped audit](../experiments/L4-grouped-exit-audit.py) and [executed continuous certificate](../experiments/L4-grouped-exit-budget-certificate.cpp).

## Appendix A. Reproducibility and limitations

The mathematical proofs above do not depend on computation. To check the smallest balanced construction directly, the archived [C++ enumerator](../experiments/independent-generation-enumerator-audit.cpp) computes the closure of every nonempty subset of five order-20 tables ($p=1,q=2$), including one unbalanced baseline, without relying on formulas for generating sets. Its exact repository blob (Git SHA-1 0be53a45f024cfc79cf2a27a5ea722fff416e709) was reproduced locally, compiled with the command below and actually executed on 24 November 2026.

~~~sh
g++ -O3 -std=c++17 independent-generation-enumerator-audit.cpp -o enumerator
./enumerator
~~~

| Array labels | Rank | Minimum-cardinality count | Inclusion-minimal enumerator | Indispensable count |
|---|---:|---:|---:|---:|
| -1,-1 | 8 | 256 | $256w^8$ | 1 |
| 0,1 | 6 | 64 | $64w^6$ | 0 |
| 1,0 | 6 | 64 | $64w^6$ | 0 |
| 2,3 | 6 | 64 | $64w^6$ | 1 |
| 3,2 | 6 | 64 | $64w^6$ | 1 |

The program reported PASS for 5,242,875 nonempty subset closures and 40,000 associativity triples, checking also the labelled ideals, the supplied products, regularity/idempotence and the characterization in Lemma 2.

Other repository scripts include [all-orders padding](../experiments/all-orders-padding-audit.js), [regular localization](../experiments/composite-regular-localization-audit.js) and [weighted graph inequality](../experiments/sharp-statistical-coefficient-audit.js). They are provided as reproducible supporting code, not required steps of the proof. Only the C++ run is newly confirmed by the local execution described above; the other programs were not rerun in this manuscript preparation. Synthetic weighted graphs need not arise from monoids, and small tested monoid families do not exercise every structural case. No exhaustive enumeration of all monoids, formal proof certification, or external independent refereeing is claimed.

## References

The following are background references and neighboring work, not a comprehensive priority survey. References and bibliographic details carried over from earlier drafts require independent verification against the source where the original retrieval evidence is unavailable. The controlling v1.11 provenance record identifies the directly supplied Chang [5] and Pin [13] extracted texts and targeted Hall–Munn [20] and East–Higgins [21] excerpts. Earlier unverified source-reading claims below are retained as historical bibliographic leads only. No historical priority verdict is made.

1. J. M. Howie, *Fundamentals of Semigroup Theory*, Clarendon Press, Oxford, 1995, Chapter 2. [Publisher record](https://academic.oup.com/book/53985).
2. R. D. Gray, The minimal number of generators of a finite semigroup, *Semigroup Forum* **89** (2014), 135–154. [doi:10.1007/s00233-013-9521-8](https://doi.org/10.1007/s00233-013-9521-8).
3. C. R. Donoven, J. D. Mitchell and W. A. Wilson, Computing maximal subsemigroups of a finite semigroup, *Journal of Algebra* **505** (2018), 559–596. [doi:10.1016/j.jalgebra.2018.01.044](https://doi.org/10.1016/j.jalgebra.2018.01.044).
4. L. Fleischer, The Cayley Semigroup Membership Problem, *Theory of Computing* **18**, article 8 (2022), 1–18. [doi:10.4086/toc.2022.v018a008](https://doi.org/10.4086/toc.2022.v018a008).
5. C.-L. Chang, Hardness of learning loops, monoids, and semirings, *Discrete Applied Mathematics* **162** (2014), 149–158. [doi:10.1016/j.dam.2013.08.012](https://doi.org/10.1016/j.dam.2013.08.012). Full extracted text (printed pp. 149–158) reviewed from the supplied Drive copy on 24 November 2026; see the linked source comparison for page-level evidence and limitations.

6. J. Zumbrägel, G. Maze and J. Rosenthal, Efficient recovering of operation tables of black box groups and rings, *IEEE ISIT* (2008), 639–643. [doi:10.1109/ISIT.2008.4595064](https://doi.org/10.1109/ISIT.2008.4595064); [arXiv:0805.0514](https://arxiv.org/abs/0805.0514). Full five-page extracted text reviewed in version 1.2; page screenshot requests failed. See the comparison report.

7. F. Ergün, S. Kannan, S. R. Kumar, R. Rubinfeld and M. Viswanathan, Spot-Checkers, *Journal of Computer and System Sciences* **60** (2000), 717–751. [doi:10.1006/jcss.1999.1692](https://doi.org/10.1006/jcss.1999.1692); [author manuscript](https://www.cs.princeton.edu/courses/archive/spr04/cos598B/bib/ErgunKKRV.pdf), introduction and Section 4.4 reviewed.

8. J. Schmid, Nongenerators, genuine generators and irreducibles, *Houston Journal of Mathematics* **25** (1999), 405–416. [Author publication list](https://www.math.unibe.ch/ueber_uns/personen/prof_em_dr_schmid_juerg/index_ger.html); [text](https://citeseerx.ist.psu.edu/document?doi=9d7ec08426729e2b97d6978c59a2802b837ec3bb&repid=rep1&type=pdf), Section 3 reviewed.

9. C. Bergman and G. Slutzki, Computational Complexity of Generators and Nongenerators in Algebra, *International Journal of Algebra and Computation* **12** (2002), 719–735. [Author copy](https://faculty.sites.iastate.edu/cbergman/files/inline-files/frattini.pdf), Propositions 3.8–3.9 and related definitions reviewed.

10. P. Lipparini, Non-generators in extensions of infinitary algebras, *Reports on Mathematical Logic* **57** (2022), 31–43. [doi:10.4467/20842589RM.22.002.16659](https://doi.org/10.4467/20842589RM.22.002.16659), Section 2 and selected further passages reviewed.

11. P. A. Grillet and M. Petrich, Ideal extensions of semigroups, *Pacific Journal of Mathematics* **26** (1968), 493–508. [Publisher PDF](https://msp.org/pjm/1968/26-3/pjm-v26-n3-p09-s.pdf). Definition 1.1, Theorem 1.2 and Theorem 4.1 with related excerpts inspected in version 1.4; PDF screenshots failed.

12. B. Le Saëc, J.-E. Pin and P. Weil, Semigroups with idempotent stabilizers and applications to automata theory, *International Journal of Algebra and Computation* **1** (1991), 291–314. [doi:10.1142/S0218196791000195](https://doi.org/10.1142/S0218196791000195); [author manuscript](https://www.labri.fr/perso/weil/publications/13.pdf), Theorems 1.1 and 4.3, Proposition 2.1 and selected related passages reviewed. Their covering result imposes structural identities on stabilizers in a new semigroup, rather than localization of witnesses in the original monoid.

13. J.-E. Pin, Green classes ruled by regular ones. [Author manuscript dated 15 April 2026](https://drive.google.com/file/d/14n3vq1NuUYGH65WIqCdo0Z7TenN-vjaB/view?usp=drivesdk), pp. 1–14; full extracted-text comparison completed in v1.11. Publication-version equivalence and earlier DOI lead not independently verified here. No visual figure inspection.

14. A. J. Cain, R. Gray and N. Ruškuc, Green index in semigroups: Generators, presentations, and automatic structures, *Semigroup Forum* (2012). [doi:10.1007/s00233-012-9406-2](https://doi.org/10.1007/s00233-012-9406-2); [arXiv:0912.1266](https://arxiv.org/abs/0912.1266). Section 4, Theorems 1–2 and 4, targeted text review in v1.6.

15. K. Alladi and P. Erdős, On an additive arithmetic function, *Pacific Journal of Mathematics* **71** (1977), no. 2. [Publisher PDF](https://msp.org/pjm/1977/71-2/pjm-v71-n2-p01-s.pdf), introduction and opening of Section 2 reviewed.

16. J. Berman, Upper bounds on the sizes of finitely generated algebras. [Author PDF](https://www.math.uic.edu/~berman/upper-bounds.pdf), Section 3, including Proposition 3.5 and Definition 3.6, targeted review.

17. B. Cha et al., An Investigation on Partitions with Equal Products, [arXiv:1811.07451v1](https://arxiv.org/abs/1811.07451) (2018), abstract, introduction and references reviewed.

18. A. Lucchini, Generating hypergraphs of finite groups, *Ars Combinatoria* **161** (2024), 17–28. [Publisher PDF](https://combinatorialpress.com/article/ars/Volume%20161/generating-hypergraphs-of-finite-groups.pdf), Section 3 reviewed.

19. A. Cherubini, J. M. Howie and B. Piochi, Rank and Status in Semigroup Theory. [Author manuscript](https://www.mate.polimi.it/wp-content/themes/mymate/send_new.php?file=553-P&tipo=1), Theorem 5.1, p. 13, targeted text read in v1.8; screenshot failed. Classical rectangular-band rank.

20. T. E. Hall and W. D. Munn, Semigroups satisfying minimal conditions II, *Glasgow Mathematical Journal* **20** (1979), 133–140. [DOI](https://doi.org/10.1017/S0017089500003840). Extracted text of Theorem 2.1 and Corollary 2.2, pp. 137–138, verified in v1.11; screenshot unavailable.

21. J. East and P. M. Higgins, Green's relations and stability for subsemigroups, *Semigroup Forum* **101** (2020), 77–86. [Author manuscript](https://repository.essex.ac.uk/24968/1/1906.02313v2.pdf). Introduction and Theorems 1–2 read in v1.11; screenshot unavailable.

## Editorial status

Internal mathematical manuscript, not a submitted or accepted paper. The user-supplied Pin text is now available; the prior access blocker is removed. The source-evidence correction at the start and the linked provenance record govern all older source-review assertions, including those embedded in references and historical notes. Bibliographic leads are retained for fresh verification, not represented as independently verified reading. The earlier directly supplied Chang text, supplied Pin text, and current Hall–Munn and East–Higgins targeted reads have direct retrieval evidence. No external referee or comprehensive priority certification. The new surjection lemma changes only the proof of size domination, not previously stated query coefficients. The exact general decision coefficient for L=4,5 remains open, but v1.12 proves a strict asymptotic separation of decision from cardinality (Theorem 13). No new literature retrieval or priority claim in v1.12. Version 1.13 proves the sharp sublinear-ideal decision coefficient and improves the explicit unrestricted limsup, while the unrestricted exact coefficient remains open; no new literature retrieval in v1.13. Version 1.14 establishes Theorem 15 (linear Z-edge sweep charge, stronger finite-size bound and explicit strict gap); a limited new web search examined result excerpts only, not full papers, and does not change PARTIAL_OVERLAP. Version 1.15 proves Theorem 16 with a six-plan weighted target budget and mixed-Z hybrid; the exact dyadic certificate bounds the remaining relaxed continuous inequality. The unrestricted optimum is still open, and PARTIAL_OVERLAP remains. Version 1.16 proves Theorem 17 using the weighted triangle charge, a restricted exceptional excess, and a new exact interval certificate for the uniform numerical bound. The unrestricted optimum is not settled, and no new lower family or historical priority verdict is claimed. Version 1.17 proves Theorem 18 with local upper-set sweeps, a sharper quadratic charge, an integrated sweep graph and a refined size-nine density split. No new historical priority verdict or unrestricted sharpness claim. Version 1.18 proves Theorem 19 symbolically, with selective absorption and a two-mass inequality; the exact coefficient remains open. A finite exact supplementary numerical audit is not a formal proof or a monoid enumeration. New literature searches examined result excerpts only; no new historical priority verdict. Version 1.19 proves Theorem 20 using two sufficient competing plans and an exact interval cover with symbolic elimination of the density. Earlier v1.15–v1.18 web-search assertions are now explicitly marked unverified; all four predecessor programs have been re-executed in this turn, with matching hashes and PASS. No new lower bound, historical priority verdict or unrestricted sharpness claim. Version 1.20 proves Theorem 21: a four-edge coexistence counterexample on compatible opposite-decision monoids and a disjoint-budget improvement of the unrestricted upper bound. The construction and continuous certificate were executed, but no new asymptotic lower bound, historical priority verdict or external review is claimed. Version 1.21 proves Theorem 22: grouped exits with higher generator-class budgets and a two-plan bound of 129/5000, supported by executed table and exact continuous audits. The general sharp coefficient and historical priority remain open; no independent referee or new asymptotic lower family. Authorship, AI assistance disclosure, independent proof review and systematic literature comparison must be settled before publication.
