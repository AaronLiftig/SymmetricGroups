# Lean proofs

The propositions of [docs/DETAILS.md](../docs/DETAILS.md), stated and proved in Lean 4 with Mathlib.

| File | What it proves |
|---|---|
| `Rows.lean` | Definitions; Propositions 2, 4 and 5 |
| `Symmetry.lean` | Propositions 1 and 3, the palindromic difference in Proposition 4, the small examples |
| `SumRelations.lean` | Proposition 6 |
| `Length.lean` | The length is the fewest swaps of neighboring entries that sort the permutation |
| `Remarks.lean` | The sum of a row, the count behind the differences, and the rows that are not log-concave |

The theorem of Gaetz and Gao that peak rows are palindromic is not proved here. It is the hypothesis
`GaetzGao` of every result that uses it: Proposition 3, the palindromic difference in Proposition 4,
the equal rows for n = 9 and 10, and `third_triple`. Conjectures B and C are stated and not proved.

To check the proofs, install [elan](https://github.com/leanprover/elan) and run, in this folder:

    lake exe cache get
    lake build

The first command downloads a prebuilt Mathlib, about 10 GB on disk.
