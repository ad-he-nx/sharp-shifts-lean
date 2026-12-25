# Sources and attribution

Adam Henriksson, [A proof of the sharp four exponentials conjecture](paper.pdf), *Strong exponential tests and single-valued polylogarithms*, 25 December 2026. [Zenodo v5](https://zenodo.org/records/25628837).

The paper, the original SharpShifts work and the comparison files are distributed under [CC BY 4.0](LICENSE). The OpenAI library and its ports retain their Apache 2.0 licenses. The manuscript gives the mathematical references and describes the use of AI tools on page 22.

| Source file | SHA-256 |
| --- | --- |
| Sharp-shifts.pdf | `23296a61dca02275fe6d5007c4bef9a77cf1cac929c8e2c2475a065a8d201a4d` |
| Sharp-shifts-with-Lean.zip | `d0179276917c5e8b1c84731904bc62dff86f0fb33cfc3a5cf80c58454eb1eaf3` |

## Exponential tests

The Lean sources are drawn from the `ExponentialTests` project accompanying the fifth version of the preprint. The [source inventory](provenance/sources.tsv) records the submitted SHA-256 digests, the corresponding paths and digests in that project, and the matching port digests where applicable. The [original toolchain](provenance/original-lean-toolchain), [Lake configuration](provenance/original-lakefile.toml) and [manifest](provenance/original-lake-manifest.json) document its dependencies.

The original `Solution.lean` appears here as [SharpShifts/Tests.lean](SharpShifts/Tests.lean). [Targets.lean](Targets.lean) imports it under that name. [Definitions.lean](SharpShifts/Definitions.lean) and [Challenge.lean](Challenge.lean) use identical Mathlib imports and mathematical definitions, including the intersection field and the rows of exponent differences. The new [Solution.lean](Solution.lean) states further consequences in this notation and prints an axiom report for every comparison theorem.

## Logarithm independence

OpenAI, *Schanuel’s conjecture*, Corollary 1.3, is reference [18] of the paper. [OpenAI.lean](SharpShifts/OpenAI.lean) invokes `Exponential.LogAI.assembled` from the [Lean proof](OAI/NumberTheory/Transcendence/Proofs/ExponentialAndLogarithmIndependence.lean). Reference [19] identifies the [original OpenAI Lean library](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean).

Of the 799 modules under [OAI](OAI/), 798 come from [Evan Sinclair Smith’s Lean 4.35.0 port](https://github.com/evnsnclr/alaoglu-erdos-palomar/tree/718922c74061d83e54d24dcba6246f2320d7128b/OAI), based on [OpenAI’s Lean sources](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean). The remaining file, [Fields/Option.lean](OAI/NumberTheory/Transcendence/Fields/Option.lean), is the OpenAI source included in the v5 distribution. Only the imported library modules are included.

The [OpenAI license](licenses/Apache-OpenAI-Lean.txt), [port license](licenses/Apache-Lean-Port.txt), [port notice](licenses/Lean-Port-NOTICE.txt), [earlier port license](licenses/Apache-Erdos364-Port.txt), [earlier port notice](licenses/Erdos364-Port-NOTICE.txt) and [original notice](licenses/Original-NOTICE.txt) are preserved. References to other projects in those notices describe the original distributions.
