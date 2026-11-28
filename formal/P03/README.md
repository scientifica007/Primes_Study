# P03 formal verification — FV-P03-02

**Date:** 28/11/2026. **Status:** Foundations built in run 46168867936; first full build failed in OracleModel; dependency audit skipped. Second CI (46169537961) also failed, with one rewrite error in OracleModel; beta-reduction repair pending new CI. Model remains uncertified.

Source: [manuscript v1.21](https://github.com/scientifica007/Primes_Study/blob/83b737a5a3bc3b91afe03837a54057cfe64a26c2/priority/manuscripts/sharp-indispensable-query-complexity.md), Git blob `21152a90f38ec6cc23b0e7a2270388a3569ba5e4`. No change to source branch, main or general formal branch. No T numbering. Dedicated branch: research/P03-formal-verification.

Goal: formalize Theorem 1 first, then assess Theorems 11, 12, 13 and later bounds for publication. Do not extend P03 research while dependencies are being audited. The manuscript remains a research draft; formal verification is not proof of historical priority or publishability.

- [Dependency map and acceptance gates](DEPENDENCIES.md)
- [Declaration/status register](STATUS.csv)
- [First batch review](reviews/FV-P03-01.md)
- [Second batch review](reviews/FV-P03-02.md)
- [Foundations](P03/Foundations.lean)
- [Oracle model](P03/OracleModel.lean)
- [CI](../../.github/workflows/p03-formal-verification.yml)

Build locally from this directory: `lake exe cache get`, `lake build`, `lake env lean Audit.lean`. Lean and Mathlib v4.19.0, dependency manifest reused byte-for-byte from general formal branch commit 0b5aa3c1e7c7c60415b9714aa588192bb2be8011. No local Lean executable available in the creation environment; CI evidence must be recorded only after actual completion. This initial batch does not establish Theorem 1 or an asymptotic coefficient.

Publication is a subsequent decision: select only proven and semantically reviewed claims, verify source evidence, obtain independent specialist review, document human and AI contributions and follow journal policies. Do not use unsupported historical retrieval or execution assertions as publication evidence.
