# Four Theorems in Four-Dimensional Quantum Gravity from Null-Cone Quantization

*Unitary Page Curve, Bulk Quantum Extremal Surfaces, Wormhole Factorization, and Quantum Focusing Bounds*

This repository contains a Lean formalization of conditional implications in 4D null-cone quantum gravity, based on the foundational framework:

> V. Chandrasekaran, "An algebraic quantization of gravity from the null cone",
> Leinweber Institute for Theoretical Physics, Stanford University (2026),
> arXiv:2611.34924v1 [hep-th] (25 Nov 2026).

## Contents

- [`NullConeGravity.lean`](NullConeGravity.lean): the formalization.

Key features of the current version:

1. A genuine function `neg_log : R -> R` on `OrderedScalar R`, making surprisal depend only on the probability, with `neg_log one = zero`. This proves `S_vN_le_one` (`S_vN D <= 1`) and `pure_state_zero_entropy`.
2. A constructive proof of the Section 5.4 zero-norm remainder (`section5_4_null_state_zero_norm`), built from an explicit orthonormal product basis and complex ring identities with no assumed fields.
3. Zero global `axiom`s, zero `sorry`s, and kernel-certified non-vacuousness (`all_models_nonvacuous`).

## License

See the source file header for framework attribution.
