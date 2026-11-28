# P03 formal verification — FV-P03-04

**Date:** 28/11/2026. **Status:** FV-P03-02 Repair A passed full build and all 28 dependency checks in [run 46170057425](https://github.com/scientifica007/Primes_Study/actions/runs/46170057425), commit `3b11752bb08fc5cc48ed7b627629f059d320ebfc`. F0/F1 internally reviewed; independent review pending. M0 accepted internally on the fixed labelled model; independent review pending. FV-P03-03 Repair A passed full build and 53 dependency checks in [run 46171634303](https://github.com/scientifica007/Primes_Study/actions/runs/46171634303), commit `63fad20bfbff51c82446c993ab507cb21d678542`. FV-P03-03 Repair B passed complete build and all 70 dependency checks in [run 46172812277](https://github.com/scientifica007/Primes_Study/actions/runs/46172812277), commit `2adbaeb4a1aecd9ff6bebeea6c6d1355e323d558`. FV-P03-03 final closure passed all 88 checks in [run 46174420126](https://github.com/scientifica007/Primes_Study/actions/runs/46174420126), commit `5044c53df30860ebd0f53e105ba1928d2d343921`. FV-P03-04 Repair A passed all 114 checks in [run 46176811041](https://github.com/scientifica007/Primes_Study/actions/runs/46176811041), commit `71ff49f469aa1ba1521873f4150b5dd9b66527d6`. FV-P03-04 Repair B passed all 131 checks in [run 46177729494](https://github.com/scientifica007/Primes_Study/actions/runs/46177729494), commit `7d3a41efc761cc4ee092d271e8fb177b3b70bcea`. GreenCardinality drafts pending CI and final review.

Source: [manuscript v1.21](https://github.com/scientifica007/Primes_Study/blob/83b737a5a3bc3b91afe03837a54057cfe64a26c2/priority/manuscripts/sharp-indispensable-query-complexity.md), Git blob `21152a90f38ec6cc23b0e7a2270388a3569ba5e4`. No change to source branch, main or general formal branch. No T numbering. Dedicated branch: research/P03-formal-verification.

Goal: formalize Theorem 1 first, then assess Theorems 11, 12, 13 and later bounds for publication. Do not extend P03 research while dependencies are being audited. The manuscript remains a research draft; formal verification is not proof of historical priority or publishability.

- [Dependency map and acceptance gates](DEPENDENCIES.md)
- [Declaration/status register](STATUS.csv)
- [First batch review](reviews/FV-P03-01.md)
- [Second batch review](reviews/FV-P03-02.md)
- [Third batch review](reviews/FV-P03-03.md)
- [Fourth batch review](reviews/FV-P03-04.md)
- [Green basics](P03/GreenBasics.lean)
- [Green metadata and regular idempotents](P03/GreenMetadata.lean)
- [Green cardinality and bijections](P03/GreenCardinality.lean)
- [Oracle costs](P03/OracleCosts.lean)
- [Rees bridge](P03/ReesBridge.lean)
- [Oracle normalization](P03/OracleNormalization.lean)
- [Metadata bridge](P03/MetadataBridge.lean)
- [Charged paths](P03/ChargedPaths.lean)
- [Cost comparisons](P03/CostComparisons.lean)
- [Side-data closure](P03/SideDataClosure.lean)
- [Foundations](P03/Foundations.lean)
- [Oracle model](P03/OracleModel.lean)
- [CI](../../.github/workflows/p03-formal-verification.yml)

Build locally from this directory: `lake exe cache get`, `lake build`, `lake env lean Audit.lean`. Lean and Mathlib v4.19.0, dependency manifest reused byte-for-byte from general formal branch commit 0b5aa3c1e7c7c60415b9714aa588192bb2be8011. No local Lean executable available in the creation environment; CI evidence must be recorded only after actual completion. These batches do not establish Theorem 1 or an asymptotic coefficient.

Publication is a subsequent decision: select only proven and semantically reviewed claims, verify source evidence, obtain independent specialist review, document human and AI contributions and follow journal policies. Do not use unsupported historical retrieval or execution assertions as publication evidence.
