# SymmetricGroups

Tables and code for a simple counting question about shuffled lists of numbers. In 2019 I helped with a research project with the authors of [arXiv:2001.07325](https://arxiv.org/abs/2001.07325). My part was to compute the tables in [this Google Sheet](https://docs.google.com/spreadsheets/d/1s9cs7yTAHibGVSuVyzM0xjJRaYs3-RtTjm1MlKPQG1U/edit?usp=sharing) and color the patterns I noticed.

## The idea

Shuffle the numbers 1 to n, for example 2 5 1 4 3. Draw it as a line and it looks like a mountain range. A **peak** is a number bigger than both of its neighbors.

![The permutation 2 5 1 4 3 drawn as dots joined by lines, with the two peaks highlighted.](docs/img/a-mountain.svg)

The **length** of a shuffle counts how scrambled it is: the number of pairs that are out of order.

![The entries 2 5 1 4 3 in boxes, with five arcs joining the pairs that are out of order.](docs/img/b-inversions.svg)

Now take every shuffle with the same peaks and count how many have each length. That list of counts is one row of the sheet.

![All 24 permutations of 1 2 3 4 as small mountain plots in three groups by peak set, each labeled with its length.](docs/img/c-all-of-four.svg)

## What the rows show

- **They read the same forwards and backwards.** For rows grouped by peak position this follows from [Gaetz and Gao, Corollary 10](https://arxiv.org/abs/1912.04933) (2019 preprint, published 2021).
- **Rows grouped by peak value can dip in the middle.** When they do and when they don't is still an open question.

  ![Bar chart of the row 0 1 1 0 1 1 0 with the empty middle bar shaded.](docs/img/e-pinnacle-dip.svg)

- **Some rows add up to other rows**, and some different peak patterns give exactly the same row. Short proofs, also checked in [Lean](https://github.com/AaronLiftig/math-research/tree/main/MathResearch/Permutations), explain some of these.

  ![Three bar charts: the row for peak set {2} plus the row for {2, 5} equals the row for {3}, n = 6.](docs/img/f-sum-relation.svg)

## Try it

    pip install -r requirements.txt
    python -m symgroups table --kind peak --n 6
    python -m pytest

## More

- [Full details](docs/DETAILS.md): definitions, every pattern with its proof or status, known errors in the sheet, and how to use the code.
- [The historical 2019 tables](https://docs.google.com/spreadsheets/d/1s9cs7yTAHibGVSuVyzM0xjJRaYs3-RtTjm1MlKPQG1U/edit?usp=sharing) and [documented cell errors](docs/DETAILS.md#known-errors-in-the-sheet)
- [arXiv:2001.07325](https://arxiv.org/abs/2001.07325), the paper from the project
