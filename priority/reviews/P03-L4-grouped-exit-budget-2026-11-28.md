# P03 — Grouped exits and higher-generator cost

28 November 2026. Starting commit 3787dd66f75628d741b08bf1844d3a4a1d0aa7ba, manuscript v1.20, registry v51. Internal study on the scientific-priority branch.

## Statement and proof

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

## Executed verification

The two files were actually created and executed locally in this round. Their locally computed Git blob hashes were checked against the uploaded blobs.

- [Grouped-exit audit](../experiments/L4-grouped-exit-audit.py) (blob 4e1645d72e1a6ec3dd72715673e884c2a7e1473f), executed with Python and NumPy. Three stacked-band families (trivial, mixed and cyclic unit actions), four presence masks each, order 51. All 12 tables passed the complete associativity check (1,591,812 triples), exterior nonself factorization tests, least stabilizer and nonregularity checks, principal-ideal inference pretests, exterior generating-set closure, witness-presence recovery and the cost inequality. Within each family, the quotient and all labelled principal left/right/two-sided ideals agree for all four masks. The planner uses these metadata and the fixed exterior generating set; the full multiplication values are used for verification. The script docstring's informal description of pairs should be read according to these actual loops: three families of four tables, twelve total.
- Each group consists of two right-zero bands of size six, with a higher rectangular band providing generators and a common right endpoint of dimensions $(2,9)$. In the trivial unit action family, 24 raw positions per table give 12 queries (six transitions into another group member, eighteen immediate external-exit vertices, twelve distinct exits, no cycles). In the mixed family: 24 to 10 (twelve within-block transitions, four cross-group transitions, eight immediate external-exit vertices, six distinct exits, four cycles). In the cyclic family: 24 to 8 (twenty-four internal transitions, eight cycles, no exits). Totals in the order (vertices, queries, within-block transitions, grouped transitions, immediate external-exit vertices, distinct exits, cycles): [288,120,144,40,104,72,48]. Exact supplementary integer checks of the scalar envelopes (AB) and its excess/incoming consequences: 190991, PASS. The example targets have sizes two and three; these tests exercise the compression lemma rather than realizing a full six-coordinate exceptional block. No claim that all possible monoids or all structural branches were tested; the discard branch was not exercised here. The dual follows algebraically by transposition and was not separately executed.
- [Continuous certificate](../experiments/L4-grouped-exit-budget-certificate.cpp) (blob 08ef7a257992d5ab12c9a3944a5e3311cc6a19d7), compiled with g++ -O3 -std=c++17 and executed: PASS visited=19305191 accepted=9652596 excluded=0 depth=36 gamma=25800000/1000000000 D=1048576. Exploratory floating-point optimization produced approximately 0.02561984 and was used only to choose the conservative rational threshold, not as proof. The new obstruction fractions and gap were separately verified by Python Fraction. No independent referee, Lean/GAP certification, exhaustive monoid enumeration or complete six-plan algorithm implementation is claimed.

## Actual source search, 28 November 2026

Two actual web queries in this round:
- finite semigroup relative generating sets Green classes maximal subsemigroups directed graph generators right zero bands
- semigroup multiplication table oracle query complexity generators Green relations factorization

The returned indexed excerpts included Graham, Graham and Rhodes, [Maximal subsemigroups of finite semigroups](https://mathweb.ucsd.edu/~ronspubs/68_02_semigroups.pdf) (Green/Rees coordinates for regular classes); Cain, Gray and Ruskuc, [Green index in semigroups: generators, presentations and automatic structures](https://research-repository.st-andrews.ac.uk/handle/10023/2760) (rewriting and relative Schützenberger groups); Donoven, Mitchell and Wilson, [Computing maximal subsemigroups of a finite semigroup](https://arxiv.org/abs/1606.05583) (graph reductions and generating data); and East et al., [Computing finite semigroups](https://doi.org/10.1016/j.jsc.2018.01.002) (strongly connected components and Green structure). Excerpts only; no new full-paper text or screenshots were examined. Classical relative generation and graph methods are not novel claims. None of these excerpts is sufficient for a theorem-level comparison to (Z) or (AA). The v1.11 and v1.19 source qualifications remain controlling; historical search claims not independently supported by an available retrieval trace should not be counted as confirmed source reviews. PARTIAL_OVERLAP remains provisional; historical priority is not established. No new source copy requested.

## Next study

Investigate actual *union* cost of higher-generator exits across different right endpoints, including shared opposite-edge queries and SCC seed counts, rather than paying each grouped plan in isolation. Seek a sharper global relation between the mass of outside upper classes and the residual positive excess in (AB). Do not assume that the sufficient compression condition is automatic or that the numerical obstruction is realizable. The unrestricted coefficient remains open.