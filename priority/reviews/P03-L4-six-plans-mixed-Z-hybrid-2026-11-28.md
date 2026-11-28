# P03: six-coordinate weighting and hybrid mixed-Z charge
28 November 2026. Internal mathematical development on scientific-priority only. Starting branch head ae6855fe9f3b9389556179169d3f6b5355e06704 (v1.14; five commits ahead of the handoff SHA). No new T numbers or main edits.

## 1. Result and scope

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

## 2. Targeted critical review and limitations

The original v1.13 generator-sweep report and v1.14 linear-Z report and manuscript Sections 2–5 and 9–13 were consulted, with selected related report information and source provenance. No new independent external refereeing. The SCC lemma counts Green classes met, not rank; the generating word over exterior letters is chosen from the quotient. For the sweep, if its first K-entry is strictly above C, a later first entrance to C uses a known K-factor product and contradicts pretests. To see the one-sided J-class inequality for the preceding suffix, transport any first-entry witness to the fixed target member and multiply its right factor on the right by the canonical right stabilizer idempotent. Its J-class cannot increase and localization gives the canonical J-class. This justifies the equality of the suffix class with the endpoint. No invalidation of Theorems 14–15 found in this targeted check.

The new six-plan weights were chosen to satisfy both the rate bound and the mass charge. The hybrid argument separates Z-to-Z edges (direct, bounded block size) from mixed edges, where it retains both a mass bound and a sweep bound. It does not assume independent oracle entries or that numerical configurations are algebraically realizable. For the general bound the residual gap remains: the mixed charge may be positive when both the relevant target mass and the exterior residual mass have positive density. The full coefficient 1/40, existence of the unrestricted ordinary limit, and any stronger positive-density lower construction are not established. The guaranteed gap from 1/36 is now about 1.54690e-5, versus 3.70358e-6 in v1.14 (about 4.18 times the old gap, not a 4.18-fold cost reduction). No new lower bound. No change to Theorem 12.

## 3. Executed verification

The script [L4-mixed-Z-hybrid-certificate.js](../experiments/L4-mixed-Z-hybrid-certificate.js) was run locally with Node. Output: PASS; B=190, q=1975; 10,973 boxes visited; 8,140 accepted, 90 excluded; depth 15; 410 feasible small-coordinate subset/dimension checks; two exceptional cases (the two degenerate shapes, all six coordinates). Exact comparisons use BigInt for the interval bounds and final rational inequalities. Executed Git blob SHA-1 aca22185a9e3d0ae77f723ea6cc5601d77ebc716. The coordinate checks are supplementary to the algebraic argument; the interval covering is a certificate of a continuous numerical inequality, not exhaustive testing of monoids. No new monoid enumeration, no rerun of the inherited full-table sweep harness, no Lean/GAP certification, and no external review.

## 4. Priority and evidence

PARTIAL_OVERLAP remains. On 28 November the literal web queries "finite semigroup multiplication table query complexity Green relations generators deterministic decision oracle weighted graph" and "semigroup oracle query complexity indispensable generators finite monoids multiplication table generating sets" returned indexed excerpts, including [Computing finite semigroups](https://doi.org/10.1016/j.jsc.2018.01.002), [On the Complexity of the Cayley Semigroup Membership Problem](https://doi.org/10.4230/LIPIcs.CCC.2018.25), and [The quantum query complexity of the semigroup product problem](https://arxiv.org/abs/2609.39974). Only search-result snippets were examined. The latter snippet concerns queries to input letters with a supplied multiplication table, not the table-entry oracle here. No full text or visual figure was newly examined; no negative historical priority conclusion. Pin folder listing confirmed both PDFs are still present; no rereading of their text in this round, no additional reference copy needed. v1.11 source-evidence correction remains controlling.

## 5. Next study

Keep the six-coordinate weighted rate and its mass-32 exception. Try to charge only genuinely double-role Z vertices, using direct mixed edges and the target budget instead of the entire mixed-region sweep, with the negative mass-deficit terms retained from the high/main estimates. Seek a bound that reaches 1/40 uniformly, or an actual monoid lower construction exceeding it; a numerical relaxation above 1/40 alone does not disprove the conjecture. 
