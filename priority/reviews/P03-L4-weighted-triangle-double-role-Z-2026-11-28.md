# P03: weighted triangle charging for double-role Z vertices
28 November 2026. Internal mathematical development on research/scientific-priority only. Starting head 8d93ac58d550a8f0602c04e0a1319d26e78ea337 (v1.15). No main edits or T numbers.

## 1. Question and negative result

The task is to charge mixed edges using both local target budgets and the Green incidence constraint, retaining the main edge rate. The naive local extension of the two-plan surcharge fails in the six-plan relaxation: let the central dimensions be $\lambda=1,\rho=2$, central area 2 with a size-2 target and weight $1/10$. Let $z$ have $l=5,r=10,N=50$, with both mixed edges of area 10 and a size-10 target each, hence normalized mixed rates $p=q=1$ and weights 1. The budget of those two targets is 20 but $N(p+q-1)=50$. Thus the proposed independent double-role mass charge of $10(w_{xz}+w_{zy})$ does not suffice. This is a numerical counterexample to a proposed relaxation lemma, not a monoid construction, and not a counterexample to the conjecture $D_L/n^2\to1/40$.

The central normalized rate is only $1/2$ here, which is precisely information discarded by the naive charge. The following proof keeps it.

## 2. Theorem and proof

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

## 3. Executed checks and limitations

The new [certificate](../experiments/L4-weighted-triangle-charge-certificate.js) was actually executed locally using Node on 28 November. PASS: B=200, q=925, 11173 boxes visited, 8290 accepted, 90 excluded, depth 12; nine area checks of (I), exact arithmetic check of the naive surcharge counterexample, exact comparison of the certified threshold and the new rational upper coefficient with the v1.15 coefficient. The executed file Git SHA-1 is 06ebbb288763dd88097ff2811f3a1f9b7485b475. The predecessor v1.15 script was independently reconstructed from the repository text, hash matched aca22185a9e3d0ae77f723ea6cc5601d77ebc716, and rerun: PASS, 10973 boxes, 8140 accepted, 90 excluded, depth 15, 410 small-coordinate checks and two exceptional cases. No new monoid enumeration, no full-table sweep rerun, no formal Lean/GAP proof, no external refereeing. The proof of the graph inequality is symbolic; the uniform explicit numerical bound uses the finite exact interval covering. A preliminary floating-point exploration was used only to choose B and the split threshold, not to establish the result.

The new coefficient 341843121/12321000000 is approximately 0.0277447545653762; the gap from 1/36 increases from 1.5469013e-5 to 3.3023212e-5, a factor of about 2.1348. This is an improvement in the guaranteed gap, not a factor-of-two reduction in query count. The decisive new structural conclusion is the clipped double-role graph estimate, with surcharge 5 eta / 6 and residual terms explicitly restricted to exceptional blocks. The proposed full bound $(m+\eta)^2/40+o(n^2)$ has not been established. No new lower-bound family and no change to the count theorem.

## 4. Priority and evidence

PARTIAL_OVERLAP remains. Targeted search on 28 November used the literal queries "weighted triangle graph inequality Motzkin Straus weighted edges triangle free continuous quadratic optimization" and "finite semigroups multiplication table oracle query complexity generating sets Green relations indispensable elements". Search-result snippets only: [On standard quadratic programs with exact and inexact doubly nonnegative relaxations](https://doi.org/10.1007/s10107-020-01611-0) describes a generalized Motzkin–Straus connection to quadratic optimization; [Weighted Turán Theorems With Applications to Ramsey-Turán Type of Problems](https://doi.org/10.1002/jgt.23244) describes graph Lagrangians; [Computing finite semigroups](https://doi.org/10.1016/j.jsc.2018.01.002) concerns computing subsemigroups via Green relations and subgroups. The algebraic localization and local weighted-graph allocation here are specific to our oracle model; the general concentration and quadratic-optimization ideas have classical precedents. No new full texts, theorem-level comparison, visual inspection or historical novelty verdict. The controlling v1.11 source-evidence correction is unchanged; no reference copy currently needed.

## 5. Next study

The residual obstruction is now the actual area-nine exceptional blocks (weight one, all six sizes), including their possible mixed-region incidence and the generator-sweep correction when residual exterior mass is large. Try to charge the excess locally using the actual distributions of L and R generator classes among the exceptional endpoint neighborhoods, rather than the global residual mass R. Alternatively derive stronger arithmetic/Green incompatibility between neighboring exceptional edges and construct a realizable counterexample if the stronger bound fails. Do not treat the clipped graph alone as a query algorithm.