# Dependency map — manuscript v1.21, Sections 1–7

| Node | Exact scope | Dependencies | Status at FV-P03-04 |
|---|---|---|---|
| F0 | Labelled finite carrier, associative unital table, positive words, E | none | build + audit pass at Repair A; internal review pass; independent review pending |
| F1 | Lemma 2, including equivalence of positive derivations and words | F0 | build + audit pass at Repair A; internal review pass; independent review pending |
| M0 | Reduced/strong side data, fixed ideal, rank, ordinary and minimal counts, deterministic adaptive/nonadaptive query costs | F0 | 88 audited declarations; internal semantic acceptance on Fin n at L=0; independent review pending; explicit transport required for later non-Fin n constructions |
| G0 | finite Green stability, D=J, H-size identity, regularity | F0 | GreenBasics and GreenMetadata build and audit pass; GreenCardinality drafts pending CI and final review |
| L3 | local family factorization, exterior invariance, regular interior signatures, nonregular missing/present dichotomy | F0,G0,M0 | not formalized |
| A0 | eqs (1),(2): minimum rank, leading coefficient, prime-factor multiplicity and composite status recovery | L3,F1 | not formalized |
| L4 | exterior transport, known-presence pretests and first entry | G0,L3,M0 | not formalized |
| L5 | least stabilizer classes, localization, size domination, representative pairs | L4,G0 | not formalized |
| L6 | three-region weighted graph inequality (4), including empty groups | finite sums, ordered arithmetic | not formalized |
| T7 | nonadaptive upper bound (5) with integer B≥2, size s≥1; (6) and s=4 | A0,L5,L6,M0 | not formalized |
| L8 | every W array yields associative monoid; ideal and all strong data invariance | M0,G0 | not formalized |
| L9 | exact r, H, E=empty vs singleton, including positive unit generation | L8,F1,A0 | not formalized |
| L10 | exact pq−1 on promise; adversary zero transcript, adaptive and nonadaptive | L8,L9,M0 | not formalized |
| T1 | all orders n≥23 parity padding; uniform upper remainder; squeeze all eight costs | T7,L10 and exact model bridge | not formalized |

Theorem 1: for each of both models and each of decision/counting × adaptive/nonadaptive, ordinary limit of worst optimal cost divided by n² is 1/16, with lower floor((n−14−δ)²/16)−1−δ (δ=n mod 2) and upper n²/16+O(n^(5/3)). No substitution by order-wise examples or merely asymptotic lower bound on a subsequence. Preserve labels and all strong data; an identity constant must not be supplied freely.

## Model gaps to close before theorem-level acceptance

- Prove the masked-table relation plus proper-ideal assumptions is equivalent to the labelled Rees quotient and quotient map (including identity label, zero, quotient products with ideal arguments). Rank existence/uniqueness, g_r positive, H's meaning as the whole coefficient sequence, and all stronger-data fields need semantic review.
- Use a fixed labelled carrier Fin n (or prove cardinal-preserving relabelling). Define nonempty fibres using reference table/ideal, then optimal cost by existence and least natural budget, and worst cost by finite maximum. Prove bounded-depth strategy model matches deterministic query algorithms restricted to the fibre (impossible branches may stop), nonadaptive Finset model agrees with query-list cost, and exact output semantics (true=empty). Show full-table solvability, monotonicity and decision-from-count.
- Establish exact finite-dimensional lower family, including odd padding and equality of side data, before claiming an all-orders bound. The no-free-identity convention is mandatory.
- No theorem may be admitted as a local assumption for a later theorem advertised as fully verified; if a conditional lemma is useful, label it conditional and expose the premise.
- Map each declaration to a frozen statement and review its quantifiers, hypotheses, and semantics separately from compilation. Require checked build, prohibited-token scan, dependency audit, and evidence tied to exact commit. Standard axioms only (propext, Classical.choice, Quot.sound). A successful CI run cannot close a missing semantic bridge.
- Numerical programs in the source branch are not Lean proofs; record execution evidence only from actual verified runs. No historical-priority claim without independently checked sources. In particular previous source-review assertions v1.15–v1.21 and the evaluation conversation with no recoverable tool result are unverified, not negative searches. Correct earlier unsupported citations before publication. Do not treat this inherited branch as audited source material.

## Publication milestones

First core theorem, then sharp extensions (T11), all-fixed-level count (T12), separation (T13) and later refinements only as needed. Review mathematical correctness and source priority independently. Preserve historical source; prepare a distinct publication manuscript after scope is chosen. 

## Verified build evidence
Run 46170057425 / job 141056210423 at commit `3b11752bb08fc5cc48ed7b627629f059d320ebfc`: full build and all 28 listed dependency checks passed. F0/F1 internally accepted, independent review outstanding. M0 is partial; no downstream theorem is certified by this run. See [batch report](reviews/FV-P03-02.md).

## FV-P03-03 scope
New drafts in OracleCosts and ReesBridge; prior build evidence remains tied to Repair A. Pending CI; no new certification. Adaptive known-cell pruning and exact cost model normalization, list-to-set converse, h_r=g_r and complete metadata review remain open. See [batch report](reviews/FV-P03-03.md).

## FV-P03-03 Repair A and continuation
Run 46171634303 / job 141061138879 at commit `63fad20bfbff51c82446c993ab507cb21d678542`: all 53 declaration audits and complete build passed. OracleCosts and ReesBridge internally checked against their precise definitions; model bridge remains partial. New OracleNormalization and MetadataBridge declarations pending CI. Main theorem uses L=0, not arbitrary L. Remaining: complete semantic review of stronger metadata and all-orders cost comparisons; demonstrate exact charged-path model equivalence and labelled relabelling where needed. No Green results yet.

## FV-P03-03 Repair B
Run 46172338656 / job 141063323221 at commit `8d9842ec445a92b7a4e6dc27710e6305138e2b09`: all four previously certified modules and OracleNormalization built; MetadataBridge failed at 17:32, with expected True rather than equality after simplification. No full build or dependency audit. Repair B replaces the reflexivity proof of the simplified proposition with True.intro. The 53 previously audited declarations retain their verified evidence; nine normalization declarations have build evidence only; eight metadata declarations remain pending full build and audit. No changes to the manuscript, statements, dependency lock, or audit gates.

## FV-P03-03 Repair B — verified seventh CI
run 46172812277 job 141064791998 commit 2adbaeb4a1aecd9ff6bebeea6c6d1355e323d558: all seven library build targets and 70 declaration dependency checks passed. Normalization and metadata declarations now have build and audit evidence. Complete charged-path equivalence (not merely bounded-tree normalization), labelled-carrier transport if needed, explicit comparison of the eight worst-cost quantities and final strong-side metadata semantics remain open. M0 is partial. Independent review and all downstream results remain pending.

## FV-P03-03 final closure drafts
ChargedPaths, CostComparisons and SideDataClosure added; prior 70 checked declarations unchanged. Exact charge compression for finite raw trees on feasible histories, all-eight endpoint comparisons at L=0, actual quotient payload and redundancy of rank/leading coefficient in strong payload, finite H coefficient support. New declarations pending CI and final semantic review. Fixed labelled carrier Fin n is the chosen manuscript realization; any constructions on other carriers must later exhibit transport or use explicit Fin n labels. A terminating deterministic algorithm on a finite fibre unfolds to a finite tree by the maximum raw query count over that fibre; impossible branches can stop. This algorithm-to-tree explanation is a mathematical model interpretation, not a Lean theorem about arbitrary programs. No T1 proof or G0 acceptance.

## FV-P03-03 acceptance and FV-P03-04 start
run 46174420126 job 141069782959 commit 5044c53df30860ebd0f53e105ba1928d2d343921: complete build and all 88 exact declaration audits passed; 13 declarations have no dependencies on the allowed standard axioms. Internal semantic acceptance of M0 for the deterministic fixed labelled carrier Fin n and L=0. Finite raw tree model with free internal calculation; arbitrary programs interpreted by finite feasible-history unfolding, not independently formalized. Non-Fin n constructions must be transported explicitly when used. Independent specialist review pending. G0 now drafted in GreenBasics, with remaining Green lemma cardinal identities, regular idempotents and reduced data recovery to be checked; no L3 or T1 acceptance.

## FV-P03-04 Repair A
Run 46175254854 / job 141072381900 at commit `b34b12cc52305fb844fccf8aba629b192bc5cd8d`: locked dependencies and prohibited-token scan passed; all nine existing source modules built; GreenBasics failed with one reported diagnostic at 57:8 in greenJ_iff_mutual (rewrite could not find twoSidedIdeal T x under the folded JLe predicate). Whole build failed and dependency audit of 114 declarations was skipped. Repair exposes both subset goals and transports membership in each direction using equality of the ideals. All statements and previous checked files preserved. Repair A requires new CI; G0 remains partial.

## FV-P03-04 Repair A and GreenMetadata
run 46176811041 job 141077260439 commit 71ff49f469aa1ba1521873f4150b5dd9b66527d6: complete build and all 114 exact declaration audits passed; 23 declarations with no axiom dependencies. GreenBasics internally reviewed as classical finite-monoid facts matching Section 2. GreenMetadata adds witness forms of L/R, idempotent local identities, finite one-sided inverse criterion, quotient lifting of exterior regularity, known-product recovery of interior regularity, and invariance of units, Green relations and J preorder from reduced data. New drafts pending CI. Green lemma bijections and size identity still open; no G0 closure or L3 acceptance.

## FV-P03-04 Repair B
Run 46177125103 / job 141078240301 at exact commit `8ef4845c6ea40e82a471bc6c88bc9f353f75de67`: locked dependencies and prohibited-token scan passed; all ten previously certified source modules built. GreenMetadata failed with one reported diagnostic at 179:31 in reduced_green_determined. Unfolding GreenH after GreenL and GreenR reintroduced the folded predicates, leaving the H-component equivalence unproved. Repair unfolds GreenH first and simplifies GreenL, GreenR, GreenJ and JLe along with the supplied ideal equalities in a single simp only pass. No statement or earlier verified source altered; audit of 131 declarations skipped and must be rerun. G0 partial; class-size identity remains open.

## FV-P03-04 Repair B and GreenCardinality
run 46177729494 job 141080127920 commit 7d3a41efc761cc4ee092d271e8fb177b3b70bcea: complete build and all 131 exact declaration audits passed; 27 declarations without dependencies on the permitted standard axioms. GreenMetadata internally reviewed against manuscript Section 2. GreenCardinality now drafts explicit Green lemma translations, class equivalences, rectangular intersections, incidence swap and exact product equivalence; size identity and constancy pending CI. G0 remains partial until full build/audit and semantic review. No L3 or T1 acceptance.
