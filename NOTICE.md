# Sources and attribution

Adam Henriksson, [A proof of the sharp four exponentials conjecture](paper.pdf), *Algebraic independence of single-valued polylogarithms*, 25 December 2026.

The PDF is unchanged from [Zenodo v3](https://zenodo.org/records/25625491). The preprint and the original SharpShifts work are distributed under [CC BY 4.0](LICENSE). The same license applies to the adaptations of that work and the new comparison files. The OpenAI library and its compatibility changes retain their Apache 2.0 licenses. The manuscript gives the mathematical references and describes the use of AI tools on page 14.

| Source file | SHA-256 |
| --- | --- |
| Sharp-shifts.pdf | `3008423ba7b44d7424a891b7b632a9ea4cc14e6d08dde86f88d2f0a26dd73e29` |
| Sharp-shifts-with-Lean.zip | `9cc87dccd7ca8541ce263efc6d87b97093ad9faace622fd9d99ae065364490a9` |

## SharpShifts

The [source inventory](provenance/sources.tsv) records the SHA-256 digest of each Lean file and the digests of the matching inputs, where available. The [original toolchain](provenance/original-lean-toolchain), [Lake configuration](provenance/original-lakefile.toml) and [manifest](provenance/original-lake-manifest.json) document the v3 build.

Eleven proof modules in [SharpShifts](SharpShifts/) come from the v3 archive. [Definitions.lean](SharpShifts/Definitions.lean) repeats the mathematical definitions from the standalone challenge with exactly the same Mathlib imports. This keeps Lean’s generated auxiliary declarations consistent across the two builds. The port uses Lean 4.35.0 in place of 4.34.1. Imports and declarations are public in the module system. The proof in `Classification.lean` uses `IsConcreteLE.exists_of_lt`, and `Powers.lean` uses the updated implicit field argument to `uniqueFactorizationMonoid_adjoin`.

[Challenge.lean](Challenge.lean) and [Solution.lean](Solution.lean) adapt the definitions and proofs in `Statements.lean`, `Explicit.lean`, `Displays.lean` and `Manuscript.lean`. The middle case of equation (2) uses rational matrices of nonzero determinant. The comparison specializes the shift field as in the final paragraph of Section 2. The complete development for the larger fields is available with the v3 preprint.

## Logarithm independence

The proof uses OpenAI, *Schanuel’s conjecture*, Corollary 1.3, cited as [15] in the preprint. The v3 sources use [openai/math at 25d68c07](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean). The v3 wrapper `MixedTate.algebraicIndependent_logarithms` invokes `Exponential.LogAI.assembled` directly. [OpenAI.lean](SharpShifts/OpenAI.lean) imports that [proof assembly](OAI/NumberTheory/Transcendence/Proofs/ExponentialAndLogarithmIndependence.lean) directly. The definition of `LogAI` and the assembly file agree byte for byte with v3.

Of the 799 modules under [OAI](OAI/), 798 come from [Evan Sinclair Smith’s Lean 4.35.0 port](https://github.com/evnsnclr/alaoglu-erdos-palomar/tree/718922c74061d83e54d24dcba6246f2320d7128b/OAI), based on [OpenAI’s Lean sources](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean). The remaining file, [Fields/Option.lean](OAI/NumberTheory/Transcendence/Fields/Option.lean), comes directly from v3. Only the imported library modules are included.

The [OpenAI license](licenses/Apache-OpenAI-Lean.txt), [port license](licenses/Apache-Lean-Port.txt), [port notice](licenses/Lean-Port-NOTICE.txt), [earlier port license](licenses/Apache-Erdos364-Port.txt), [earlier port notice](licenses/Erdos364-Port-NOTICE.txt) and [original notice](licenses/Original-NOTICE.txt) are preserved. References to other projects in those notices describe the original distributions.
