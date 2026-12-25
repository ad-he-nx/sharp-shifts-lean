# A proof of the sharp four exponentials conjecture

Adam Henriksson

[Preprint](paper.pdf) · [Statements](Challenge.lean) · [Proofs](Solution.lean) · [Formalization metadata](formalization.yaml)

Let $x_1,x_2$ and $y_1,y_2$ be two pairs of complex numbers, each linearly independent over $\mathbb Q$. Waldschmidt’s sharp four exponentials conjecture allows an algebraic number $\beta_{ij}$ to be subtracted from each product. If all four numbers

$$
\exp(x_i y_j-\beta_{ij}) \qquad (1\leq i,j\leq 2)
$$

are algebraic, then $x_i y_j=\beta_{ij}$ for every $i,j$.

What happens if the shifts are allowed to be transcendental? Put $\tau=2\pi i$. For $x=(1,\tau)$ and $y=(\tau,1)$, subtracting the shifts $0,1,\tau^2,0$ in row order leaves $\tau I_2$. All four exponentials equal one. Thus equality can fail over $\mathbb Q(\tau^2)$. Over $\mathbb Q(\tau^3)$ equality still holds.

## The classification

Let $K$ be the field of complex numbers algebraic over $\overline{\mathbb Q}(\tau)$. For $\mathbb Q\subsetneq F\subseteq K$, let $\mathcal E(F)$ consist of all matrices $(x_i y_j-\beta_{ij})$ with shifts in $F$, subject to the same independence and exponential conditions. Write $d=[F(\tau):F]$.

| Degree | Possible matrices |
| --- | --- |
| $d=1$ | All rational matrices multiplied by $\tau$ |
| $d=2$ | Zero and all invertible rational matrices multiplied by $\tau$ |
| $d>2$, including infinite degree | Only zero |

Every matrix in the table occurs. If $F=\mathbb Q$, the set is empty.

## Main statements

The comparison uses the namespace `SharpShiftsV3`.

| Declaration | Statement |
| --- | --- |
| `sharp_four_exponentials` | For algebraic shifts, every product equals its shift. |
| `algebraic_shifts` | The zero matrix is the unique attainable matrix over the algebraic numbers. |
| `rational_shifts` | No admissible matrix exists over the rationals. |
| `classification` | The three cases in the table give the exact set of differences. |
| `torsion` | Each of the four exponentials is a root of unity. |
| `power_shifts` | For a field of algebraic numbers, adjoining $\tau^m$ gives degree $m$ for $\tau$ and the corresponding set of differences, for every positive integer $m$. |
| `corollary7` | The product and rectangle tests hold precisely when $d\ne 2$. The sharp three and five exponentials tests each hold precisely when $d>2$. |

## Proof

The [logarithm independence theorem](SharpShifts/OpenAI.lean) supplies the algebraic independence of rationally independent logarithms of algebraic numbers. A [change of variables](SharpShifts/Transport.lean) reduces the problem to a [determinant of degree at most two](SharpShifts/Necessity.lean). Its linear and quadratic coefficients distinguish the three cases. [Explicit constructions](SharpShifts/Classification.lean) prove the converse in each case.

The comparison covers the sharp four exponentials conjecture in full and the cases of Theorem 1 and Corollary 7 over subfields of $K$. The larger fields of periods and single-valued polylogarithms, and the extension by multiple zeta values, are treated in the complete v3 archive. Those extensions lie outside this comparison.

## Verification

The proof uses Lean 4.35.0 and [Mathlib at the pinned revision](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). The results have not been independently reviewed.

```sh
python3 scripts/check.py
lake exe cache get
lake build Challenge Solution
python3 scripts/audit.py
```

[Challenge.lean](Challenge.lean) states the seven targets using Mathlib alone. Each `sorry` marks a statement for comparison. [Solution.lean](Solution.lean) supplies the proofs and reports their axiom dependencies. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

On Linux with Bubblewrap available, `bash scripts/verify-comparator.sh` runs the local comparison. The [GitHub workflow](.github/workflows/preflight.yml) runs Palomar’s full preflight. See [Sources and attribution](NOTICE.md) for the Lean dependencies, licenses and changes from v3.

#### Preprint versions

[Zenodo v1](https://zenodo.org/records/25140354) · [Zenodo v2](https://zenodo.org/records/25620068) · [Zenodo v3](https://zenodo.org/records/25625491)
