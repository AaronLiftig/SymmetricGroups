# SymmetricGroups: full details

This is the long version of the [README](../README.md): definitions, every pattern with its proof or status, the known errors in the sheet, usage and the layout of the code.

This repository is about a counting question on permutations. In 2019 I helped with a research project with the authors of [arXiv:2001.07325](https://arxiv.org/abs/2001.07325). My part was to compute tables for that question, for every permutation group S_n with n from 3 to 10, and to lay them out in a [Google Sheet](https://docs.google.com/spreadsheets/d/1s9cs7yTAHibGVSuVyzM0xjJRaYs3-RtTjm1MlKPQG1U/edit?usp=sharing). I color-coded the patterns I noticed. This repository holds the code behind the sheet, rewritten as a small Python package, together with checks of every pattern up to n = 20 and short proofs of the ones that can be proved. The tables, the colors and the patterns are from 2019. The package, the proofs and the checks were added in December 2026.

## The idea in pictures

Put the numbers 1 to n in some order, for example 2 5 1 4 3. That is a **permutation**. There are n! of them: 120 for n = 5, and more than 3.6 million for n = 10.

Plot a permutation as dots, with the position along the bottom and the value up the side, and it looks like a mountain range. A **peak** is a position whose value is higher than both of its neighbors. The **peak set** is the set of those positions. The **pinnacle set** is the set of the values found at the peaks.

![The permutation 2 5 1 4 3 drawn as dots joined by lines, with the two peaks highlighted.](img/a-mountain.svg)

*The permutation 2 5 1 4 3. Its peaks are at positions 2 and 4, so its peak set is {2, 4}. The values there are 5 and 4, so its pinnacle set is {4, 5}.*

A second idea measures how scrambled a permutation is. An **inversion** is a pair of entries that are out of order, a bigger number sitting before a smaller one. The **length** of a permutation is its number of inversions. It is also the fewest swaps of neighboring entries needed to sort it. The sorted order 1 2 3 4 5 has length 0.

![The entries 2 5 1 4 3 in boxes, with five arcs joining the pairs that are out of order.](img/b-inversions.svg)

*Each arc joins a pair of entries that are out of order. Five arcs, so the length is 5.*

Now fix a peak set, say {2}, and look at all the permutations that have exactly that peak set. Count how many have length 0, how many have length 1, and so on. That list of counts is a **row**. The same can be done for a pinnacle set. One row of the sheet is one such list. For n = 4 there are only 24 permutations, so the whole thing fits in one picture.

![All 24 permutations of 1 2 3 4 as small mountain plots in three groups by peak set, each labeled with its length.](img/c-all-of-four.svg)

*All 24 permutations of 4, grouped by peak set. Counting the lengths within a group gives one row of the table.*

Two words describe the shape of a row. It is **palindromic** if it reads the same backwards. It is **unimodal** if it is weakly increasing up to some point and weakly decreasing from there. A plateau at the top is allowed.

![Bar chart of the row for peak set {2, 4} with n = 6, symmetric about a dashed center line.](img/d-peak-row.svg)

*A row for a peak set: palindromic and unimodal, with the center of symmetry dashed.*

![Bar chart of the row 0 1 1 0 1 1 0 with the empty middle bar shaded.](img/e-pinnacle-dip.svg)

*The smallest pinnacle row that is not unimodal: pinnacle set {3}, n = 4. The shaded dip is the reason.*

The sum relations and the equal rows described under [What the patterns are](#what-the-patterns-are) look like this.

![Three bar charts: the row for peak set {2} plus the row for {2, 5} equals the row for {3}, n = 6.](img/f-sum-relation.svg)

*A sum relation at n = 6: the rows for {2} and {2, 5} add to the row for {3}.*

![Two identical bar charts for the peak sets {2, 4, 7} and {2, 5, 7} at n = 9.](img/g-same-row.svg)

*Different peak sets can give the same row. At n = 9 the first example is {2, 4, 7} and {2, 5, 7}.*

The figures are drawn by a standalone script, not by the package.

## Contents

1. [The idea in pictures](#the-idea-in-pictures)
2. [Definitions](#definitions)
3. [The Google Sheet](#the-google-sheet)
4. [What the patterns are](#what-the-patterns-are)
5. [Known errors in the sheet](#known-errors-in-the-sheet)
6. [Quick start](#quick-start)
7. [Tests and checks](#tests-and-checks)
8. [Layout of the repository](#layout-of-the-repository)
9. [Related work](#related-work)

## Definitions

A permutation of {1, ..., n} is written as a list, for example `2 5 1 4 3`.

* **Length.** The length is the number of inversions, the pairs of positions i < j with w(i) > w(j). In `2 5 1 4 3` the inversions are 2 1, 5 1, 5 4, 5 3 and 4 3, so the length is 5. Lengths run from 0 to n(n-1)/2.
* **Peak.** A peak is an interior position whose value is larger than both neighbours. Positions are counted from 1. In `2 5 1 4 3` the peaks are at positions 2 and 4.
* **Peak set.** The set of peak positions. Here it is {2, 4}.
* **Pinnacle set.** The set of values at the peaks. Here it is {4, 5}.

Write K_n(S) for the list whose entry k is the number of permutations of {1, ..., n} of length k with peak set S, and Q_n(P) for the same count with pinnacle set P. Each list is called a row. Adding up a row gives the number of permutations with that peak or pinnacle set.

A small example. Exactly four permutations of {1, 2, 3, 4} have pinnacle set {3}: `1 3 2 4`, `2 3 1 4`, `4 1 3 2` and `4 2 3 1`, of lengths 1, 2, 4 and 5. So

    Q_4({3}) = 0 1 1 0 1 1 0

This row is the smallest one that is not unimodal: it rises, falls to 0, and rises again.

Shape words used below. A row is **palindromic** if it reads the same backwards, **unimodal** if it rises and then falls, and **log-concave** if each entry squared is at least the product of its two neighbours. Zeros at the two ends are ignored. Zeros in the middle count.

## The Google Sheet

[Symmetric Groups by Aaron Liftig](https://docs.google.com/spreadsheets/d/1s9cs7yTAHibGVSuVyzM0xjJRaYs3-RtTjm1MlKPQG1U/edit?usp=sharing) has three tabs.

**Peak.** The rows K_n(S) for every peak set and every n from 3 to 10, 85 rows in all. A peak set and its reverse, the set you get by sending position i to n + 1 - i, always have the same row, so they share one row of the sheet, labelled for example `[2] [5]`. Colors:

* Yellow marks the central coefficient or coefficients of a row.
* In the block of columns AW to BC, a yellow row and a cyan row add up to a green row, coefficient by coefficient. There are ten such triples, for n = 5 to 8. Magenta cells in column AW count the triples for each n.
* An orange row label marks two different peak sets, not reverses of each other, whose rows are identical. This first happens for n = 9 and again for n = 10.
* Further down, rows 107 to 147 hold the differences K_n(S) - K_(n-1)(S). Magenta cells mark coefficients where the difference is not symmetric.
* A side table counts peak sets up to reversal by their number of peaks and links the OEIS sequences A001224, A102526, A140106, A194211 and A005993.

**Pinnacle.** The rows Q_n(P) for every pinnacle set and every n from 3 to 10, 272 rows. Within each n the rows are sorted by their central coefficient. The label color records the shape of the row:

* green: unimodal;
* orange: not unimodal, with a local maximum in the center;
* cyan: not unimodal, with a local minimum in the center.

**PinnacleModePatterns.** The pinnacle sets of each n in the same order and colors, with the number of sets of each color. Together with the empty set they add up to the binomial coefficient of n - 1 and the integer part of (n - 1)/2, which is OEIS A001405.

In the Peak rows for n = 7 and 8, and the Pinnacle rows for n = 6, 7 and 8, the right half of most rows is a formula that copies the left half. In those rows the sheet assumes the row is palindromic and does not show it. The other rows hold plain values.

## What the patterns are

Each item says what is claimed and how sure it is. The labels mean:

* **Known** is a published theorem.
* **Proved** means a proof is given below. Each is short and elementary, and each was also tested on every case within the stated bound. The propositions are also proved in Lean 4. Those proofs are kept with my other Lean proofs in [math-research](https://github.com/AaronLiftig/math-research/tree/main/MathResearch/Permutations). An earlier copy is in the git history of this repository, at commit `64e4f82`.
* **Conjecture** means it holds in every case I checked and I have no proof.

All checks run from `python -m checks`, described below. By default peak rows are checked for n up to 20 and pinnacle rows for n up to 10. Pinnacle rows come from brute force over all permutations, which takes about two minutes for n = 11 and about twenty for n = 12. The pinnacle counts for n = 11 and 12 below were checked with `--pinnacle-max 12`.

### Palindromic rows

* **Pinnacle rows are palindromic. Proposition 1, proved.** Reversing a permutation keeps its pinnacle set and sends length k to n(n-1)/2 - k.
* **Peak rows are palindromic. Known.** Reversal sends peak set S to its reverse, so palindromicity of K_n(S) itself is a real statement. It was proved by Gaetz and Gao, arXiv:1912.04933. The sheet shows it for n up to 6 and for n = 9, 10. Here it is confirmed for every peak set with n up to 20.

### Rows that are sums of two rows

Write [n] for the row 1 1 1 ... 1 with n ones, and write S + 1 for the set obtained by adding 1 to every element of S. Multiplying a row by [n] means adding up n shifted copies of it.

**Proposition 2, proved.** Let S be a peak set of {1, ..., n-1}.

* (a) If 2 is in S then K_n(S + 1) = [n] K_(n-1)(S).
* (b) If S is empty or its largest element is at most n - 3, then K_n(S) + K_n(S with n-1 added) = [n] K_(n-1)(S).
* (c) If 2 is in S and its largest element is at most n - 3, then K_n(S) + K_n(S with n-1 added) = K_n(S + 1).

*Proof.* For (a), write a permutation of n letters as w = a w', where w' is the rest relabelled to a permutation of n - 1 letters. The first letter a adds a - 1 inversions, so the length is a - 1 plus the length of w'. A peak of w at position i of at least 3 is a peak of w' at position i - 1. Position 2 of w is a peak only if w(2) > w(3). When w' has a peak at position 2 we have w(2) < w(3), so position 2 is not a peak of w. Hence w has peak set S + 1 exactly when w' has peak set S, whatever a is, and summing over a = 1, ..., n gives the factor [n]. For (b), write w = w'' b with last letter b. The last letter adds n - b inversions. Whether a position up to n - 2 is a peak depends only on the first n - 1 letters. So the permutations whose first n - 1 letters have peak set S are exactly those with peak set S or S with n - 1 added, and summing over b gives [n]. Part (c) combines (a) and (b). ∎

Seven of the ten colored triples in the sheet are instances of (c), after reversing some of the sets. One example is K_5({2}) + K_5({2, 4}) = K_5({3}). The other three are explained by Proposition 6, which is numbered last because it was proved last.

**Proposition 6, proved.** Let R be a non-empty peak set with largest element r, and let n be at least r + 5. Then K_n(R with n-1 added) + K_n(R with r+2 and n-1 added) = K_n(R with r+3 added).

*Proof.* For a cut k, let C_n(k) be the row of the permutations of n letters whose first k letters have peak set R and which have no peak after position k + 1. Let D_n(k) be the same row without the condition on the first k letters. Rearranging the first k letters changes neither the letters behind them nor the peaks after position k + 1, and the inversions inside the first k letters add to the rest. So C_n(k) is K_k(R) times a row B_n(k) that does not depend on R, and D_n(k) is [k]! B_n(k), where [k]! = [1][2]...[k] is the row of all permutations of k letters.

Removing the first letter of a permutation of n letters moves every later position down by one, so D_n(k+1) = [n] D_(n-1)(k) for k at least 1. Take k = r + 1. Position k cannot be a peak next to the peak at r, so the letter after the first k is free and K_(k+1)(R) = [k+1] K_k(R). Together these give C_n(k+1) = [n] C_(n-1)(k).

Now read off both sides. After a peak at r the next possible peak is at r + 2. So C_n(r+2) = K_n(R) + K_n(R with r+2) + K_n(R with r+3), and C_(n-1)(r+1) = K_(n-1)(R) + K_(n-1)(R with r+2). By Proposition 2(b), which applies because r + 2 is at most n - 3, multiplying the second by [n] gives K_n(R) + K_n(R with n-1) + K_n(R with r+2) + K_n(R with r+2 and n-1). Comparing the two sides proves the claim. ∎

For R = {2} it says that K_n({2, n-1}) + K_n({2, 4, n-1}) = K_n({2, 5}) for every n of at least 7. Two of the remaining triples are the cases n = 7 and n = 8. The third, K_8({2, 6}) + K_8({2, 4, 6}) = K_8({3, 6}), is the n = 7 case shifted by Proposition 2(a), after reversing two of the sets.

Most sum relations for larger n are not explained. At n = 15 there are 806 relations among the rows. Of these, 89 follow from Proposition 2, directly or by shifting, and 234 follow once Proposition 6 is used too. A description of all of them is open.

### Different peak sets with the same row

The sheet marks, for n = 9, that {2, 4, 7} and {2, 5, 7} have identical rows, and for n = 10 that {2, 4, 8} and {2, 6, 8} do. For n up to 8 two peak sets that are not reverses of each other never share a row.

**Proposition 3, proved, using the palindromicity theorem above.** Let M be a set with {2} ∪ M ∪ {n-2} a peak set of {1, ..., n}, and let n - M be the set of numbers n - m for m in M. Then K_n({2} ∪ M ∪ {n-2}) = K_n({2} ∪ (n - M) ∪ {n-2}).

*Proof.* Call the two sets T and U. The reverse of T in {1, ..., n} is U + 1, and U contains 2. Reversal keeps the row, so Proposition 2(a) gives K_n(T) = K_n(U + 1) = [n] K_(n-1)(U). Exchanging the roles of M and n - M gives K_n(U) = [n] K_(n-1)(T). Finally U is the reverse of T in {1, ..., n-1}, so K_(n-1)(U) = K_(n-1)(T). ∎

Both orange pairs in the sheet have M = {4}. This does not explain every coincidence. For n = 11 the rows of {2, 4, 7, 10} and {2, 5, 7, 10} are equal too, and a full description of when two peak sets share a row is open.

### Differences between consecutive n

Below the main table the sheet subtracts K_(n-1)(S) from K_n(S). This counts the permutations of n letters with peak set S whose last letter is not n, which the checks confirm by brute force for n up to 8. Magenta cells mark where the difference is not symmetric.

**Proposition 4, proved, using palindromicity.**

* If the largest element of S is n - 2, then K_n(S) = [n] K_(n-1)(S). The difference K_n(S) - K_(n-1)(S) is then K_(n-1)(S) added to itself shifted by 1, 2, ..., n - 1 places, which equals K_(n-1)(S) multiplied by [n-1] and moved one place to the right. Both factors are palindromic, so the difference is palindromic once the leading zero is removed.
* K_n(empty set) is the product of 1 + q^k for k = 1, ..., n - 1.
* K_n({2}) = q (1 + q + ... + q^(n-3)) times the product of 1 + q^k for k = 1, ..., n - 2.
* K_n({2}) - K_(n-1)({2}) = q^(n-2) (1 + q + ... + q^(n-2)) times the product of 1 + q^k for k = 1, ..., n - 3.

*Proof.* If the largest element of S is n - 2, the reverse of S in {1, ..., n} is U + 1 where U is the reverse of S in {1, ..., n-1}, and U contains 2. With palindromicity and Proposition 2(a), K_n(S) = K_n(U + 1) = [n] K_(n-1)(U) = [n] K_(n-1)(S). A permutation with no peak falls to 1 and then rises, which gives the product for the empty set. Proposition 2(b) with S empty, and K_n({n-1}) = K_n({2}) by reversal, give K_n({2}) = [n] K_(n-1)(empty) - K_n(empty), which simplifies to the formula. The difference follows by subtracting. ∎

**Conjecture B.** For a non-empty peak set S of {1, ..., n-1}, the difference K_n(S) - K_(n-1)(S) is palindromic, after removing end zeros, only if the largest element of S is n - 2 or S = {2}. Checked for every n from 4 to 20, and consistent with all ten differences the sheet marks.

### Counting rows and relations

Peak sets of {1, ..., n} up to reversal are counted by OEIS A001224. From n = 9 on, the number of different rows is smaller, because of the coincidences above. The table also counts the sum relations K_n(A) + K_n(B) = K_n(C), taking A and B as an unordered pair of peak sets up to reversal. The first count lets each C vary over all peak sets with the right row. The second counts different triples of rows once.

| n | peak sets | up to reversal | different rows | relations | relations, distinct |
|---|---|---|---|---|---|
| 5 | 5 | 4 | 4 | 1 | 1 |
| 6 | 8 | 5 | 5 | 1 | 1 |
| 7 | 13 | 9 | 9 | 3 | 3 |
| 8 | 21 | 12 | 12 | 5 | 5 |
| 9 | 34 | 21 | 20 | 11 | 9 |
| 10 | 55 | 30 | 29 | 19 | 17 |
| 11 | 89 | 51 | 47 | 45 | 31 |
| 12 | 144 | 76 | 70 | 77 | 51 |
| 13 | 233 | 127 | 111 | 191 | 87 |
| 14 | 377 | 195 | 169 | 347 | 156 |
| 15 | 610 | 322 | 267 | 806 | 254 |

The numbers of different rows for n = 1 to 15 are 1, 1, 2, 2, 4, 5, 9, 12, 20, 29, 47, 70, 111, 169, 267. I searched the OEIS in December 2026 and did not find this sequence or either sequence of relation counts. That shows only that I did not find them.

### Shape of peak rows

**Conjecture C.** Every peak row K_n(S) is unimodal, and it is log-concave unless S is the empty set, {2} or {n-1}. Checked for all n up to 20. For n from 6 to 20 exactly those three sets fail log-concavity, and the last two share a row. For the empty set the failure is visible in the product formula of Proposition 4. Its row begins 1, 1, 1, 2, and the third entry squared is 1, which is less than 1 times 2. The same happens for {2}.

### Pinnacle rows

Pinnacle rows are palindromic by Proposition 1, but many are not unimodal. The sheet colors every row by shape, and the same classification is computed by this package. Counts for non-empty pinnacle sets:

| n | pinnacle sets | unimodal | peak in center | valley in center |
|---|---|---|---|---|
| 3 | 2 | 1 | 0 | 0 |
| 4 | 3 | 1 | 0 | 1 |
| 5 | 6 | 2 | 1 | 2 |
| 6 | 10 | 2 | 2 | 5 |
| 7 | 20 | 5 | 6 | 8 |
| 8 | 35 | 9 | 10 | 15 |
| 9 | 70 | 18 | 22 | 29 |
| 10 | 126 | 36 | 41 | 48 |
| 11 | 252 | 76 | 80 | 95 |
| 12 | 462 | 138 | 146 | 177 |

The empty set has the row that is the product of 1 + q^k for k = 1, ..., n - 1. It is unimodal for every n, a classical result with an elementary proof by Proctor (see [Related work](#related-work)), and is counted only in the second column. The three sequences of counts are not in the OEIS as far as I found.

**Open question.** For which pinnacle sets P and which n is Q_n(P) unimodal? The sheet answers this for n up to 10 and the table above extends the answer to 12. A general answer is open. Proposition 5 reduces it to sets with the largest element equal to n, plus the effect of repeated factors.

**Proposition 5, proved.** If n is at least 2 and n is not in P, then Q_n(P) = (1 + q^(n-1)) Q_(n-1)(P). Hence, if m is the largest element of P and n is at least m, Q_n(P) is Q_m(P) times the product of 1 + q^k for k = m, ..., n - 1.

*Proof.* If n is not a pinnacle, it is not at an interior position, because an interior n would be a peak. So the permutation is n w' or w' n, with w' a permutation of n - 1 letters. The neighbour of n is smaller than n in both cases, so the pinnacle set of the permutation is the pinnacle set of w'. Putting n first adds n - 1 inversions and putting it last adds none. ∎

Taking each of the 69 non-empty pinnacle sets with largest element at most 9 and extending it with Proposition 5 up to n = 20 shows that the shape often alternates with the parity of n. Of these 69 sets, 34 are never unimodal for any n up to 20, and {5, 8} and {6, 9} are unimodal for every n from their largest element to 20. At q = 1 the proposition says that the number of permutations with pinnacle set P satisfies |Pin(P; n)| = 2^(n-m) |Pin(P; m)|.

## Known errors in the sheet

An independent recomputation agrees with 12,926 of the 12,945 physical cells in the main tables. The other 19 cells are entry errors in five rows. `check-sheet` can print 20 mismatches for this historical workbook because it compares a shared row against each named set. It reads the main table ranges and checks the labeled rows present there. The workbook test also asserts the expected row and comparison counts.

| Tab and cells | n and set | In the sheet | Correct |
|---|---|---|---|
| Peak D87, E87 | 10, {2, 4, 7, 9} | 1 and 4 | 0 and 0, leftover values |
| Peak E88 | 10, {2, 4, 6, 9} and {2, 5, 7, 9} | 1 | 0, a leftover value |
| Pinnacle E27 and N27 | 6, {4, 6} | 2 and 2 | 3 and 3, one typo and its mirror |
| Pinnacle C39, E39, T39, V39 | 7, {3} | 0, 1, 1, 0 | 1, 0, 0, 1, a row shifted in places |
| Pinnacle D115 to H115 and AF115 to AJ115 | 9, {4, 6, 8, 9} | 1, 5, 14, 26, 39 and mirror | 0, leftover values |

Effects on what the sheet reports:

* The S10 sum-relation counts in AW72 and AX72 read 12 and 10. They are right for the values in the sheet and become 19 and 17 once the entries above are corrected.
* The S7 label {3} in the Pinnacle tab is colored green, because its wrong values look unimodal. The correct row 0, 1, 1, 0, 1, 2, 2, 2, ... is not unimodal. This is the only label color out of 264 that disagrees with the rule.
* In PinnacleModePatterns the counts for n = 7 read 6 unimodal, 5 with a peak in the center and 8 with a valley. They should be 5, 6 and 8. For n = 9 two listed sets have swapped colors, {4, 6, 8} and {5, 6, 9}, with no effect on the counts.

Everything else matches: all the other cells, the ten colored sum triples, the ten difference rows and the side table counts.

## Quick start

You need Python 3.10 or later.

    git clone https://github.com/AaronLiftig/SymmetricGroups
    cd SymmetricGroups
    pip install -r requirements.txt

Print a table. Peak rows come from the fast recursion and any n up to about 20 is fine. Pinnacle rows are found by brute force, which takes a second at n = 9, ten seconds at n = 10 and a few minutes at n = 11.

    python -m symgroups table --kind pinnacle --n 4
    python -m symgroups table --kind peak --n 8 --format csv
    python -m symgroups table --kind peak --n 6 --set 2,5

The first command prints

    pinnacle sets of S_4: number of permutations of each length 0, 1, 2, ...
    []: 1 1 1 2 1 1 1
    [3]: 0 1 1 0 1 1 0
    [4]: 0 1 3 4 3 1 0

Summary counts and shape tests, the content of the tables above:

    python -m symgroups patterns --n-max 12 --pinnacle-max 10

Compare a downloaded copy of the sheet with the computed tables. Download the sheet as an Excel file first. It reports 4 mismatching cells in the Peak tab, where the row with two labels counts for both sets, and 16 in the Pinnacle tab, and exits with a non-zero status when there are any.

    python -m symgroups check-sheet "Symmetric Groups by Aaron Liftig.xlsx"

Use the code from Python:

    from symgroups import peak_table, pinnacle_table
    from symgroups.patterns import modality

    peak_table(5)[(2, 4)]        # row for peak set {2, 4}
    modality(pinnacle_table(4)[(3,)])   # 'valley'

Set `SYMGROUPS_CACHE` to a folder to keep brute-force results between runs.

### Writing to a Google Sheet

`python -m symgroups export-sheet` writes a table into a worksheet, as the 2019 script did. It needs `pip install gspread` and the key file of a Google service account, whose e-mail address must have edit access to the spreadsheet. The key file is read from `--credentials` or from the environment variable `SYMGROUPS_CREDENTIALS`. It is never part of the repository, and `.gitignore` excludes the usual names. Try `--dry-run` first. The call to Google has not been run against a live sheet since the rewrite. The row building and the requests it makes are tested with a stand-in worksheet.

    python -m symgroups export-sheet --kind pinnacle --n 9 --dry-run
    python -m symgroups export-sheet --kind pinnacle --n 9 --spreadsheet "My copy" --start-row 100 --color

## Tests and checks

    pytest

The tests use hand-derived rows for n = 3 and 4, the number of peak sets, the number of pinnacle sets and the total number of permutations, the 35 totals of the table for n = 8 in arXiv:2001.07325, and the propositions for small n. A test that compares the real sheet is skipped unless `SYMGROUPS_SHEET` names a downloaded copy.

    python -m checks

This runs every check behind the claims above in about one to two minutes: the known theorem and Propositions 1 to 5 for all n up to 20 for peaks and 10 for pinnacles, Proposition 6 and Conjectures B and C up to n = 20, the counts in the tables, and the ten colored triples. It prints one PASS or FAIL line for each and exits with a non-zero status if any fail. `--peak-max` and `--pinnacle-max` change the bounds, and `--sheet FILE.xlsx` adds a comparison with a downloaded copy of the sheet.

A passing check on a bounded range is not a proof. The propositions are proved above and in Lean, and the conjectures are not proved.

## Layout of the repository

    symgroups/
      permutations.py    length, peaks, pinnacles
      distributions.py   brute-force and fast recursion for the rows
      patterns.py        palindromic, unimodal, log-concave, modality, sum relations,
                         coincident rows, differences
      workbook.py        reads a downloaded copy of the sheet and compares it
      sheets.py          optional Google Sheets export
      labels.py          row labels as written in the sheet
      reference.py       fixed reference values the code is tested against
      cli.py             python -m symgroups
    checks/              one module per group of claims; python -m checks runs them all
    tests/               pytest

The first version of this repository, from October 2019 to February 2020, held a SageMath notebook and several scripts. This version replaces them. They remain in the git history up to commit `d83f5e5`.

## Related work

This work was part of a project with the authors of [arXiv:2001.07325](https://arxiv.org/abs/2001.07325) (Diaz-Lopez, Harris, Huang, Insko, Nilsen, 2020), which studies the same distributions. Its Conjecture 1 and Problem 6.4 concern the patterns tabulated here. The row sums of the pinnacle rows for n = 8 equal the 35 totals in its Table 3, which `python -m checks` confirms. [Davis, Nelson, Petersen and Tenner](https://arxiv.org/abs/1704.05494) introduced pinnacle sets.

Other references:

* R. Davis, S. A. Nelson, T. K. Petersen and B. E. Tenner, The pinnacle set of a permutation, Discrete Math. 341 (2018), arXiv:1704.05494. This defines pinnacle sets.
* C. Gaetz and Y. Gao, On q-analogs of descent and peak polynomials, arXiv:1912.04933. This proves that the peak rows are palindromic.
* R. A. Proctor, Solution of two difficult combinatorial problems with linear algebra, Amer. Math. Monthly 89 (1982). This proves that the product of 1 + q^k is unimodal.
* S. Billey, K. Burdzy and B. E. Sagan, Permutations with given peak set, J. Integer Seq. 16 (2013).
