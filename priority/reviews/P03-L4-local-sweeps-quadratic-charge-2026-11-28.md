# P03: local generator sweeps and improved quadratic charging
28 November 2026. Internal mathematical study, starting head e718e63f8e63764a8b74b07369b8fd8e078ada4a, manuscript v1.16, candidates v47. Scientific-priority branch exclusively.

## 1. Motivation and outcome

The prior global sweeps could charge generators unrelated to an assigned canonical endpoint. The upper-set restriction is valid, but its local compression criterion is not automatic: the higher-band example in the earlier degenerate-block report shows why the generator resource can be large. No new realizable counterexample to the universal decision conjecture is claimed. A second issue is that the sufficient condition $c+p'+q'\le2$ is stronger than necessary for a quadratic mass bound. This study uses completion of the square and a fractional-linear corner maximum instead. A third step incorporates actual sweeps at large exceptional endpoints into the weighted graph, avoiding the old main-block correction.

## 2. Result and full proof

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

## 3. Reproducibility and scope

The new [exact Python audit](../experiments/L4-local-sweep-quadratic-audit.py) was actually executed in a local container in this turn. Output: B=164, q=1150, 25337 visited, 18901 accepted, 102 excluded, depth 12, 17 exact rate checks, threshold 277/10000, gamma 146689/5290000, PASS. The file's local Git blob SHA-1 was 1c45db0afedc5029a1ba53178164736f9ec0f6ef; the uploaded blob returned exactly that SHA. The continuous covering establishes the explicit numerical bound, not merely sampled points. Exploratory floating-point grids selected the fixed B and split threshold; none is used for proof. The integrated sweep result and localization are symbolic proofs; the script does not enumerate monoids, implement the sweep algorithm end-to-end or certify the algebraic proof. The predecessor certificate source was inspected; it was NOT rerun in this turn. No independent referee, Lean or GAP verification. No claim of exact optimality for the charging constants.

## 4. Priority

Two actual web searches: "weighted Motzkin Straus theorem triangle quadratic optimization simplex edge weights copositive matrix"; "finite semigroups relative generating sets Green J classes generation from above maximal subsemigroups generators". Only result excerpts, not full texts, were examined. Relevant leads: [On standard quadratic programs with exact and inexact doubly nonnegative relaxations](https://doi.org/10.1007/s10107-020-01611-0), [Computing maximal subsemigroups of a finite semigroup](https://arxiv.org/abs/1606.05583), [Maximal subsemigroups of finite semigroups](https://www.sciencedirect.com/science/article/pii/S0021980068800018), and [Green index in semigroups: Generators, presentations, and automatic structures](https://arxiv.org/abs/0912.1266) (indexed excerpt of the St Andrews repository version). These are precedents or leads for quadratic optimization and generating-set methods, not evidence of a matched or unmatched theorem for our oracle. No new source copy or figure is needed for this internal step. PARTIAL_OVERLAP and v1.11 source-evidence correction remain controlling.

## 5. Next step

The residual in (K) is a sum of local positive parts for two orientations only, not the entire small region. Try to exploit the actual generating-class counts in overlapping upper sets, or refine the numerical partition by sweeping selected small-region endpoints without creating an uncontrolled ZZ charge. The global conjecture remains open; a relaxed numerical obstruction is not an algebraic lower bound.