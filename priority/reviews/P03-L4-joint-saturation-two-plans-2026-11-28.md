# P03 — Joint saturation and competing full-endpoint sweeps

28 November 2026. Starting commit e1814c26ea631d33fae0baeca20ae75b64143412, manuscript v1.18, registry v49. Scientific-priority branch only. Internal mathematical development, no external refereeing.

## Result and proof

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

## Reproducible certificate

Compile and execute the [exact integer C++ certificate](../experiments/L4-joint-saturation-certificate.cpp) with:

~~~sh
g++ -O3 -std=c++17 L4-joint-saturation-certificate.cpp -o joint-cert
./joint-cert
~~~

Executed locally in this turn: PASS visited=26154803 accepted=13077402 excluded=0 depth=40 gamma=26400000/1000000000 D=1048576. Local Git blob SHA-1 88a70cd0dc8dba35f90d4488650914cad0cd15a6 exactly matched uploaded blob. Exploratory floating-point optimization was used to select a conservative rational threshold, not as proof. An initial attempt at a different one-plan 2D certificate at 0.02641 failed; that attempt is not a theorem or a proof premise. The accepted certificate uses the two sufficient plans and analytically eliminates the unbounded density variable. A direct independent rational calculation of the numerical obstruction gave the displayed fractions. No new monoid enumeration, end-to-end oracle-plan implementation, Lean/GAP or independent referee in this round.

## Source-evidence and execution audit (28 November 2026)

The four local predecessor files were available in the current container. All four were re-executed in this turn, and their Git blob hashes matched the repository hashes: v1.15 (aca22185a9e3d0ae77f723ea6cc5601d77ebc716; 10973 boxes), v1.16 (06ebbb288763dd88097ff2811f3a1f9b7485b475; 11173 boxes), v1.17 (1c45db0afedc5029a1ba53178164736f9ec0f6ef; 25337 boxes), v1.18 (ff48acf4cca1eda43a82cd7f5e4c6c22d3210e39; 973896 mass checks, 10201 residual checks, 63700 budget checks). All PASS. This confirms the actual current executions and stored code, not the entire preceding algebraic proofs or their historical execution dates.

The retrieval trace available for the earlier v1.15–v1.18 rounds does not independently establish the asserted web searches or their result citations. In particular the earlier v1.15 search assertions cannot be substantiated from the available turn trace. Treat the source-search paragraphs in those four reports and the corresponding log entries as unverified historical assertions, not confirmed retrieval events. This explicit correction supplements v1.11 and does not silently erase the original records. Do not rely on unverified identifiers or an alleged matching/unmatching result. The mathematical arguments do not use those alleged search results.

Two actual web searches in the present turn used the literal queries:
- weighted graph Lagrangian Motzkin Straus standard quadratic optimization piecewise quadratic simplex
- finite semigroup generators Green relations computing maximal subsemigroups relative rank

The actual result excerpts confirm bibliographic leads for East, Egri-Nagy, Mitchell and Péresse, [Computing finite semigroups](https://doi.org/10.1016/j.jsc.2018.01.002) (2019), and Donoven, Mitchell and Wilson, [Computing maximal subsemigroups of a finite semigroup](https://research-repository.st-andrews.ac.uk/handle/10023/17072) (2018); the former uses Green relations and subgroup methods for computation, factorization and membership, and the latter computes maximal subsemigroups from Green structure and subgroup information. An indexed excerpt for [a weighted clique quadratic-programming paper](https://www.dsi.unive.it/~pelillo/papers/ORL%202004.pdf) points to a generalization of Motzkin–Straus and standard quadratic optimization. These are excerpt-level leads only; no full text, theorem-by-theorem comparison or PDF screenshot inspection in this turn. No new source copy is presently required. PARTIAL_OVERLAP remains provisional; no novelty or publication claim.

## Next investigation

The remaining gap is 0.0014 above the lower coefficient. The relaxed obstruction persists even after joint optimization. It uses near-balanced X,Y and both nonsmall endpoint sets and a small positive ideal density. Study actual incidence and target budgets for the opposite original edges U-to-Y and X-to-V, rather than bounding them by all targets, and refine the overlap between old and new sweeps using actual generator L/R-class counts. Alternatively prove that no realizable compatible side data simultaneously approach the displayed envelope. Do not confuse failure of the sufficient inequality with a lower bound.