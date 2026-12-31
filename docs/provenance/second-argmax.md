# A trained network with a proved error rate

Result: `LAND-SECOND-ARGMAX-001`, module `AISafetyAtlas.Learning.SecondArgmax`.

## Source

J. Hilton and others, [*AlgZoo: uninterpreted models with fewer than 1,500 parameters*](https://www.alignment.org/blog/algzoo-uninterpreted-models-with-fewer-than-1-500-parameters/), Alignment Research Center, 26 January 2026, section "Hidden size 2,
sequence length 2". It is a post and not a reviewed paper. The code is at [alignment-research-center/alg-zoo](https://github.com/alignment-research-center/alg-zoo) (MIT-0), read at commit `4433f505a90e`.

The weights are those that `zoo_2nd_argmax(2, 2)` loads: the file `alg/zoo/2nd_argmax_2_2_1073741824_2.pth` in the public bucket `arc-ml-public`, sha256 `7d5bab82800560f24ad3f8293128abab013a749c7ef46d4e395e684b8703cea9`. Each 32-bit number is
taken as the exact fraction that it stands for.

## Print and Lean

| Point | Print | Lean |
|---|---|---|
| Network | Two hidden units, no biases, negative values cut off, two inputs | The same (`Net`, `trained`), in real numbers |
| Where it is wrong | Near the line `x_0 = x_1`, by an argument on six pieces | Between the line `x 1 = x 0` and the lines with slope `slopeRight` and `slopeLeft`, and nowhere else (`trained_not_isRight_iff`) |
| Error rate | About 1 in 13,000 | `(arctan slopeLeft - arctan slopeRight) / (2 π)` (`errorRate_trained`), between `1 / 12915` and `1 / 12914` |
| Network with simple weights | Always right | The same (`handmade_isRight`, `errorRate_handmade`) |

The relation is `RELATED`: print estimates and Lean proves. The other networks of the post are not treated.

## Check by simulation

With the weights in 32-bit arithmetic, 400,000,000 random inputs gave 30,705 errors. The formula gives 30,973 with a standard deviation of 176. This is a check of the transcription, and not a part of the proof.

## What is not shown

- The network in 32-bit arithmetic.
- Longer inputs. The post describes a network with 32 weights and an accuracy of 98.5 percent, and one with 432 weights for which no good estimate from the weights is known.
- That the method is cheaper than sampling in general. The number of pieces grows quickly with the length of the input.

## Examples

`AISafetyAtlas.Examples.Learning.SecondArgmax`: shares of the full angle (`half_plane`, `one_eighth`, `one_eighth_left`), an input that the network gets wrong (`a_mistake`) and one that it gets right (`no_mistake`), and the two networks side by side
(`trained_worse`).
