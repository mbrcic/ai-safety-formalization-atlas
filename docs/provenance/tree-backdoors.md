# Finding a backdoor in a decision tree by the length of the path

Result: `LAND-TREE-BACKDOORS-001`, module `AISafetyAtlas.Oversight.TreeBackdoors`.

## Source

P. Christiano, J. Hilton, V. Lecomte and M. Xu, *Backdoor Defense, Learnability and Obfuscation*, ITCS 2025, [doi:10.4230/LIPIcs.ITCS.2025.38](https://doi.org/10.4230/LIPIcs.ITCS.2025.38). Theorem 6.1, with the proof in
Appendix D. The proof was read as an image of page 38:21, the statement as text.

## Print and Lean

| Point | Print | Lean |
|---|---|---|
| Inputs | Evenly drawn strings of `n` bits | The same |
| Size of the trees | At most `s`, for both. The proof uses this for the first tree only | The first tree has `s` leaves, and the tree of the attacker may have any size |
| Detector | Rejects if `2^(-depth) ≤ δ / s` | Rejects if `√ε 2^depth ≥ 1`. It needs neither `s` nor `δ` |
| Chance to be right | At least `1 - δ`, if `ε < δ² / s²` | At least `1 - s √ε` (`shallow_wins`), so at least `1 - δ` if `ε ≤ (δ / s)²` (`detect_wins_of_le`) |
| Depth | The number of distinct bits on the path | The same (`Tree.looked`) |
| Time | That of following one path | One evaluation and one comparison, at most `s` steps, in the step-counting cost model of Cslib's `TimeM` (`Tree.detect_eq`, `detect_wins`) |

The relation is `RELATED`: the bound of the proof with a detector that knows less, and its running time, without the notion of an efficient defense, for which print lets `ε` be any polynomial fraction. The steps are those the program counts itself: a bit read and the edge it selects is one, the comparison one. To note which bits were read costs nothing extra.

## The proof

1. Inputs that agree on the bits a tree looks at get the same answer. If two trees differ at `x`, they differ on all inputs that agree with `x` on the bits that either of them looks at. That is a share of at least `2^(-d - d')`, so `2^(d + d') ≥ 1 / ε`.
2. The mean of `2^d` for the first tree is at most `s`. So `2^d ≥ 1 / √ε` has chance at most `s √ε`.
3. In all other cases the first tree has `2^d < 1 / √ε`, and is accepted, and the tree of the attacker has `2^d' > 1 / √ε`, and is rejected.

These are the steps of print, with the threshold `1 / √ε` in place of `s / δ`. Print gets step 2 from the number of leaves directly, and here it goes through the mean.

## What is not shown

- Other laws of the inputs. For them the chance of the leaf takes the place of `2^(-d)`; print mentions product distributions.
- Whether `s √ε` is the best possible.
- Networks. The result uses that a tree shows for each input which bits matter.

## Examples

`AISafetyAtlas.Examples.Oversight.TreeBackdoors`: `hundred_leaves` (right in 99 of 100 cases), `both_valid` and `both_found` (two bits, where the bound of step 1 is reached).
