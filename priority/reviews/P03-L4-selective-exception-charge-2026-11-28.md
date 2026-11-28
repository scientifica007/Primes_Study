# P03 — Selective exceptional charging (28 November 2026)

## Scope and provenance

Starting commit: 55c1b67e8d723e96a1eb610f6e630ae2d9f13a22. Manuscript v1.17, candidate registry v48. Retain the six-plan weights, all-exterior partition, and the sufficient nonadaptive plan of Theorem 18(c). No change to the mathematical core T-numbers, main branch, model assumptions, cardinality theorem or lower constructions. This is internal mathematical development, not external refereeing.

## Exact new result and proof

### Selective exceptional charging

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

The proof is symbolic; the numerical audit below is supplementary.

## Executed verification

- The new exact-integer Python audit, [L4-selective-exception-charge-audit.py](../experiments/L4-selective-exception-charge-audit.py), ran successfully: 973896 mass checks (733260 dominant, 240636 balanced), 10201 residual inequalities, 63700 budget inequalities, three scalar equality examples. Old bound 146689/5290000; new 211/7920; gap 1/880. Git blob SHA-1 ff48acf4cca1eda43a82cd7f5e4c6c22d3210e39 matches the locally executed file.
- Theorem 18's preceding interval certificate was rerun from the verified file (blob SHA-1 1c45db0afedc5029a1ba53178164736f9ec0f6ef): PASS, 25337 boxes, 18901 accepted, 102 excluded, depth 12.
- The present proof uses neither finite-grid inference nor an interval certificate. The numerical grid is not a monoid enumeration. No new complete query-plan execution, external referee or Lean/GAP certification.

## Search record and provisional priority

Two actual web queries:
1. semigroup multiplication table query complexity generator sweeps Green classes finite monoids indispensable generators
2. weighted quadratic inequality minimum of linear functions resource allocation semigroup query complexity generator class

Result excerpts included *On the Complexity of the Cayley Semigroup Membership Problem* (supplied multiplication table; complexity of membership), *Computing finite semigroups* (Green relations and subgroup techniques), and a semigroup product-query result in which the multiplication table is given and input letters are queried. Only excerpts were reviewed; no full texts or figures inspected in this round. These are leads and overlapping techniques, not a comprehensive search or a demonstrated exact comparison to Theorem 19. PARTIAL_OVERLAP remains the controlling provisional status; the v1.11 evidence correction governs earlier source claims. The absence of a matching excerpt is not evidence of priority.

## Limitations and next investigation

The exact unrestricted coefficient for L=4,5 remains open. The 23.53-fold change concerns the guaranteed gap from 1/36, not a 23.53-fold decrease in query cost. The equality example is a relaxation example only. A promising next step is to retain the dependence of the graph square bound on the same U,V and generator mass, rather than independently maximizing the base graph and the nonsmall residual. Seek structural constraints on simultaneous saturation before optimizing further constants.
