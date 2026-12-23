# Controllability, Observability, Realizability, and Stability of Dynamic Linear Systems in Lean 4

Lean 4 (`v4.36.0`) formalization of **John M. Davis, Ian A. Gravagne, Billy J. Jackson and Robert J. Marks II**, *Controllability, observability, realizability, and stability of dynamic linear systems*, *Electronic Journal of Differential Equations* **2009** (2009), No. 37, 1–32, built on [`timescales-lean/TimeScales`](https://github.com/timescales-lean/TimeScales) (`v0.5.0`) and Mathlib for the Archive of Formalized Time Scales (AFTS).

- **Interactive Blueprint:** https://john-m-davis-baylor.github.io/controllability-timescales-lean/blueprint/
- **API Docs:** https://john-m-davis-baylor.github.io/controllability-timescales-lean/docs/
- **Summary of corrections:** [`notes/corrections.md`](notes/corrections.md)
- **Published paper:** https://ejde.math.txstate.edu/Volumes/2009/37/abstr.html ([arXiv:0901.3764](https://arxiv.org/abs/0901.3764); the article itself is not reproduced here)
- **Licenses:** Code Apache-2.0 (`LICENSE`); Blueprint exposition CC-BY-4.0 (`blueprint/LICENSE`).

The systems are $x^\Delta=A(t)x+B(t)u$, $y=C(t)x$ on a time scale $\mathbb T$, with $A$ regressive and rd-continuous coefficients. Matrices are real or complex. Some printed statements fail on time scales with right-scattered points. For those, Lean proves the corrected statement, and most corrections come with a checked counterexample.

## Traceability

Names are in the namespace `Controllability`, and modules are in `Controllability/`.

| Paper | Lean declarations | Module |
| --- | --- | --- |
| Definitions 2.1, 3.1 | `Controllable`, `Observable` | `Basic` |
| Theorems 2.2, 3.2 | `theorem_2_2`, `theorem_3_2`, `ctrlGramian_posDef_iff`, `obsGramian_posDef_iff` | `Gramian` |
| Definitions 2.3, 3.3 | `ctrlSeq`, `obsSeq`, `hasMDerivAt_ctrlSeq`, `hasMDerivAt_obsSeq` | `VaryingRank` |
| Theorems 2.4, 3.4 | `theorem_2_4`, `theorem_3_4` | `VaryingRank` |
| Theorem 2.5, Lemma 2.6 | `theorem_2_5`, `lemma_2_6` | `Kalman` |
| Theorems 2.7, 3.5 | `theorem_2_7`, `theorem_3_5`, `rank_of_controllable`, `rank_of_observable` | `Kalman` |
| Theorems 2.9, 3.7 | `theorem_2_9`, `theorem_3_7` | `Decomposition` |
| Theorems 2.10, 2.11, 3.8, 3.9 | `theorem_2_10`, `theorem_2_11`, `theorem_3_8`, `theorem_3_9` | `Kalman`, `RankCondition` |
| Definition 4.1 | `IsRealization`, `IsMinimalRealization` | `Realization` |
| Theorems 4.2, 4.4 | `theorem_4_2`, `theorem_4_4` | `Realization` |
| Theorems 4.5, 4.6 | `theorem_4_5`, `theorem_4_6`, `transfer` | `RealizationLTI`, `Transfer` |
| Definitions 5.1, 5.3 | `IsUESDaCunha`, `IsUES`, `isUESDaCunha_iff` | `StabilityBasic` |
| Theorem 5.2 | `theorem_5_2` | `StabilityBasic` |
| Theorem 5.4 | `theorem_5_4`, `theorem_5_4_real`, `theorem_5_4_necessity` | `Spectral` |
| Definition 5.5, Theorems 5.6, 5.7 | `IsBIBO`, `theorem_5_6`, `theorem_5_7` | `BIBO` |
| Definition 5.11, Theorem 5.12 | `IsShiftBIBO`, `theorem_5_12`, `theorem_5_12_sufficiency` | `ShiftBIBO` |
| Theorem 5.13 | `theorem_5_13` | `BIBOLTI` |
| Theorem 5.15 | `theorem_5_15`, `theorem_5_15_real` | `Spectral` |
| Examples 2.8, 3.6, 4.3, 4.7, 5.8, 5.14 | `example_2_8`, `example_3_6`, `example_4_3`, `example_4_7`, `example_5_8`, `example_5_14` | `Examples` |

Counterexamples to printed statements are in the namespace `Controllability.Counterexamples`: `theorem_2_4_false`, `theorem_2_7_false`, `theorem_3_4_false`, `theorem_3_5_false`, `theorem_4_2_false` and `theorem_4_5_false` (module `Counterexamples`), and `theorem_5_2_false`, `theorem_5_4_false` and `theorem_5_13_false` (module `CounterexamplesStability`).

Two things are not formalized. Definitions 5.9 and 5.10 (shift and convolution through the Laplace transform) enter only as a hypothesis of `theorem_5_12_sufficiency`. The explicit representation (5.1) of $e_A(t,0)$ is not needed, because Theorems 5.4, 5.13 and 5.15 have direct proofs.

## Build & Verification

```bash
lake exe cache get
lake build
lake env lean scripts/audit_axioms.lean
```

All declarations compile with **0 `sorry`s** and depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Citation

```bibtex
@article{davis2009controllability,
  author  = {Davis, John M. and Gravagne, Ian A. and Jackson, Billy J. and Marks II, Robert J.},
  title   = {Controllability, observability, realizability, and stability of dynamic linear systems},
  journal = {Electronic Journal of Differential Equations},
  year    = {2009},
  volume  = {2009},
  number  = {37},
  pages   = {1--32}
}
```
