# P03 — Four-edge coexistence and disjoint target budgets

28 November 2026. Starting commit e35271666fb24a1048096414fdaaf28d28e7d204, manuscript v1.19, registry v50. Scientific-priority branch only. Internal mathematical development.

## Statement and proof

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

## Executed audits and provenance

Both C++ files were executed locally in this turn, and the locally computed Git hashes matched the uploaded blobs. To reproduce:

~~~sh
g++ -O3 -std=c++17 L4-four-edge-coexistence-audit.cpp -o coexist
./coexist
./coexist balanced
g++ -O3 -std=c++17 L4-disjoint-budget-certificate.cpp -o cert
./cert
~~~

- [Construction audit](../experiments/L4-four-edge-coexistence-audit.cpp), blob 0d6c015464e72a04877421ad9556f9864aedc9bd. First run: PASS n=376 k=169 layers=28 present_per_table=14 triples=106314752 changed_cells=384 exterior_disp=207 layer_elements_checked=336 E=0,0. Balanced run: PASS n=931 k=715 layers=150 present_per_table=75 triples=1613908982 changed_cells=2214 exterior_disp=216 layer_elements_checked=1428 E=0,5. This is full associativity checking of four specified tables, not enumeration of all monoids. The code also computes principal ideals from the tables, verifies layer dimensions, least stabilizers and the direct presence pretests on every layer member, tests the exterior nonself factorizations, directly counts nonself-factorization failures for E, compares all labelled principal ideals, quotient and K-factor products, and tests that no changed entry lies in a proper principal ideal. Equality of generating statistics follows from the symbolic factorization, not enumerating $2^{931}$ subsets.
- Exact integer Python check of the two size lists: form vectors of length six, starting (1,0,0,0,0,0), and for each size s replace coefficient i by the sum over j=0..i of old[i-j]*binom(s,j+1). Assert equal lengths, masses, products, and final vectors for the lists P,Q. Actual execution returned PASS, common coefficients through degree 5: [173047332760032188813804762453508096, 18343017272563412014263304820071858176, 974169959772601206927313910232023826432, 34556254497182727864700707526247165460480, 920941519529570593319190638639125270364160, 19665922340582996549971243695178795047714816]. Common moments of orders 1,2,4: 273,1609,84841.
- [Continuous certificate](../experiments/L4-disjoint-budget-certificate.cpp), blob 22f0f837801437c7b50fd334a1163e66d33096f4: PASS visited=60788289 accepted=30394145 excluded=0 depth=41 gamma=26100000/1000000000 D=1048576. Preliminary differential evolution yielded approximately 0.0260242 for the new envelope and was used only to select the rational threshold, not to prove it. The obstruction fractions were separately calculated with Python Fraction. No independent referee, Lean/GAP, or full implementation of the decision algorithm is claimed.

## Actual literature search in this turn

Two web queries were executed:
- finite semigroup rectangular band null ideal extension associative actions Rees quotient translational hull Grillet Petrich
- semigroup ideal extensions disjoint union rectangular bands null semigroup bitranslations

The result excerpts include Grillet and Petrich, [Ideal extensions of semigroups](https://msp.org/pjm/1968/26-3/pjm-v26-n3-p09-s.pdf), for the classical ideal-extension setting, and [The generalized translational hull of a semigroup](https://msp.org/pjm/1976/67-2/pjm-v67-n2-p13-p.pdf), for related extension constructions. A result excerpt from [Finlay Laughlan Smith's thesis](https://research-repository.st-andrews.ac.uk/bitstream/handle/10023/29260/Thesis-Finlay-Laughlan-Smith-complete-version.pdf?isAllowed=y&sequence=2) also discusses translations and bitranslations for ideal extensions. Excerpts only: no full texts, figures, or theorem-level comparison newly inspected. The classical framework is not claimed novel. The specific four-edge compatible-data construction and disjoint-budget bound remain internal results awaiting systematic comparison and independent proof review. No historical priority decision; PARTIAL_OVERLAP remains provisional. The v1.11 and v1.19 source-evidence qualifications remain in force. No additional reference copy is requested in this round.

## Next study

Reject any argument assuming that coexistence itself is impossible. Quantify the actual cost loss due to unit-orbit invariance (the concrete construction has unit orbits of size three on the degenerate endpoints), and compare with alternative higher-band constructions that do not use these orbits. Retain the disjoint budget when attempting to compress exceptional blocks. Investigate necessary conditions for simultaneous saturation rather than simply improving continuous constants. The general decision coefficient remains open.