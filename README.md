# A proof of the sharp four exponentials conjecture

**Strong exponential tests and single-valued polylogarithms**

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

## Sharp and strong four exponentials

Write $V_F$ for the $F$-linear span of $1$ and all logarithms of nonzero algebraic numbers. The strong test asks whether, for two pairs linearly independent over $F$, at least one product $x_i y_j$ lies outside $V_F$.

For $F\subseteq K$ the strong test holds exactly when $d\ne 2$. The sharp three and five exponentials tests hold exactly when $d>2$. Over the algebraic numbers all these tests hold.

Other fields separate the sharp and strong assertions. Take a basis $z_0=\tau,z_1,z_2,\ldots$ of the logarithms over $\mathbb Q$ and a coefficient field $B$ as in Section 12. Assign distinct positive integers $e_i$ to the basis elements, with $e_0=1$. Let $F_e$ be the algebraic closure in $\mathbb C$ of the field generated over $B$ by $z_i/\tau^{e_i}$ for $i>0$.

For $S=\lbrace e_i:i\ge 0\rbrace$ the sharp assertion holds precisely when $S$ is sum-free. The strong assertion holds precisely when $S\cup\lbrace 0\rbrace$ is a Sidon set. The odd positive integers are sum-free, while $1+5=3+3$. Permuting the odd exponents with $e_0$ fixed gives continuum many distinct maximal proper algebraically closed subfields of $\mathbb C$ on which the sharp assertion holds and the strong one fails.

## Formal statements

The [comparison](comparator.json) covers 34 statements in the namespace `SharpShiftTests`. The [alignment table](formalization.yaml) identifies each statement and its proof module.

| Preprint | Results | Lean sources |
| --- | --- | --- |
| §§1–2, 8 | Sharp four exponentials, the classification, roots of unity and the degree tests | [Tests](SharpShifts/Tests.lean) |
| §10 | Ordinary and strong four exponentials, the three and five exponentials tests and the transcendence of $\exp(\pi^2)$ | [Targets](Targets.lean) · [Tests](SharpShifts/Tests.lean) |
| §11 | Weak four exponentials, products of logarithms and common real exponents of algebraic bases | [TwoLogs](TwoLogs.lean) · [PowersOfBases](PowersOfBases.lean) |
| §§12–13 | Maximal subfields, bounded degree, the two exponent criteria, intersection ranks and Laurent monomial generators | [Continuum](Continuum.lean) · [InfiniteIntersections](InfiniteIntersections.lean) · [MonomialGenerators](MonomialGenerators.lean) |
| §14 | Orbits of normalized logarithms of algebraic nomes and their transcendence degree over $K$ | [ModularNomes](SharpShifts/Extension/ModularNomes.lean) |
| §§15–16 | Polynomial exponentials, independence of logarithmic monomials and finite products of exponential values | [PolynomialExponentials](PolynomialExponentials.lean) · [ExponentVectors](ExponentVectors.lean) · [PowerProducts](PowerProducts.lean) |

The proof starts from [OpenAI’s logarithm independence theorem](SharpShifts/OpenAI.lean). OpenAI also proved ordinary and strong four exponentials over the algebraic numbers. For the sharp form, a [change of variables](SharpShifts/Transport.lean) reduces the argument to a [determinant of degree at most two](SharpShifts/Necessity.lean). [Explicit constructions](SharpShifts/Classification.lean) give the converse in each case.

The sharp conjecture is compared for arbitrary algebraic shifts. The field classification and the rank of the nome arguments use $K$ as defined above. Section 16 is represented by multiplicative independence modulo algebraic numbers. The larger period fields, the modular invariant and the relative algebraic independence results belong to the separate `Periods` project in the [v5 archive](https://zenodo.org/records/25628837).

## Verification

The proof uses Lean 4.35.0 and [Mathlib at the pinned revision](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). The results have not been independently reviewed.

```sh
python3 scripts/check.py
lake exe cache get
lake build Challenge Solution
python3 scripts/audit.py
```

[Challenge.lean](Challenge.lean) gives the 34 theorem statements using Mathlib alone. Each `sorry` marks a statement for comparison. [Solution.lean](Solution.lean) imports the proof modules, relates their notation to the statements and reports their axiom dependencies. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

On Linux with Bubblewrap available, `bash scripts/verify-comparator.sh` runs the local comparison. The [GitHub workflow](.github/workflows/preflight.yml) runs Palomar’s full preflight. See [Sources and attribution](NOTICE.md) for the Lean dependencies, licenses and adaptations of the v5 sources.

#### Preprint versions

[Zenodo v1](https://zenodo.org/records/25140354) · [Zenodo v2](https://zenodo.org/records/25620068) · [Zenodo v3](https://zenodo.org/records/25625491) · [Zenodo v4](https://zenodo.org/records/25627185) · [Zenodo v5](https://zenodo.org/records/25628837)
