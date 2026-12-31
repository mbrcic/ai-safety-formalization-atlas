# How much a model can hold, and power-law limits in size and data

Rows `LAND-SCALING-LIMITS-001` (part d), `LAND-SHARED-RULE-CAPACITY-001` (part e), `LAND-RESHAPE-COST-001`, `LAND-CONTEXT-PRICE-001` and `LAND-MEMORY-PRICE-001` (part f), modules `AISafetyAtlas.Learning.JointLimits`, `AISafetyAtlas.Learning.SharedRules`,
`AISafetyAtlas.Learning.ReshapeCost`, `AISafetyAtlas.Control.ContextPrice` and `AISafetyAtlas.Learning.PoisonCount`, and before them
rows `LAND-WEIGHT-CAPACITY-001` (with part g), `LAND-SCALING-LIMITS-001`, `LAND-MEMORY-PRICE-001` and `LAND-FREE-ENERGY-SCALING-001`, modules `AISafetyAtlas.Learning.WeightCapacity`,
`AISafetyAtlas.Learning.ScalingLimits`, `AISafetyAtlas.Learning.AddressLimits`, `AISafetyAtlas.Learning.MemoryPrice` and `AISafetyAtlas.Learning.FreeEnergyScaling`. All rows are `RELATED` and do not count toward headline coverage.
The hashes of the files that were read are in `source_catalog`. All were read as text, so formulas should be compared with the pages before they are quoted.

| Printed | Here | Relation |
|---|---|---|
| Allen-Zhu and Li, Theorem 3.2: a lower bound on `log |W|` by the losses on names and values | `saving_le`, `entropy_sub_le` | the same kind of count, for any finite set of states and independent facts; print has the structure of its data set and terms of lower order |
| Wang, Xu and Guo, Theorem 3.1: the least average error at `B` bits, by the rate-distortion function | `answered_le` | a different statement: a bound on the share of tables of facts for which few mistakes are possible, with abstention. Print bounds the average error of a learner that answers everything |
| Vardi, Yehudai and Shamir, Theorem 6.1: `W` weights of `B` bits have a VC dimension of order `W B + W log W` | `card_le_of_robust` | the count for a fixed architecture, with robustness to changes of `δ` in place of `B` bits. The term `W log W` counts architectures |
| their Theorem 6.2: `N` points with about `N / B` weights of about `B` bits, for `B` up to about `√N` | `exists_robust` | only that so many contents can be written and read by some rule; that a ReLU network can read them is not proved here |
| Dębowski, Theorem 5: a lower bound with exponents `(1 - β) / β` for the entropy of the model and `1 - β` for data, where use falls like `k ^ (-1 / β)` | `power_law_le`, `data_le` | the same exponents with `α = 1 / β`, for a finite table of facts and finitely many states. Print is about a process and treats both limits at once. The rate for data is `data_power_law_le` |
| Michaud et al., exponents `α` for size and `α / (α + 1)` for data, if use falls like `k ^ -(α + 1)` | `power_law_le`, `data_le` | both exponents as lower bounds for every model, with `α + 1` written as `α` (`data_power_law_le` for data) |
| Huang et al., Theorem 3: the best narrow layer of a linear model keeps the features with the largest product of frequency and strength | `isLeast_of_price` | the same rule for facts and a limited number of states, with any way of storing |
| Bialek, Nemenman and Tishby: the subextensive entropy grows like `(K / 2) log N` for `K` parameters and like a power of `N` for infinitely many | `freeEnergy_le_log_of_parts`, `freeEnergy_power_le`, `le_freeEnergy_power` | proved for independent parts used by a power law, where print argues with methods of physics for smooth densities. For fixed `K` only the upper bound is proved |
| Boucheron, Garivier and Gassiat, Theorem 6: under an envelope `C k ^ -α` the redundancy is between the orders `n ^ (1 / α)` and `n ^ (1 / α) (log n) ^ (1 - 1 / α)` | `factEnergy_power_le`, `le_factEnergy_power` | the order `N ^ (1 / α)` on both sides, for a learner that knows the frequencies. Print is about the worst case over unknown frequencies |
| Dębowski, Theorem 5: both limits in one bound | `memory_add_data_le` | the same idea for a finite table of facts, explicit at every price of memory and for every frequency |
| Dębowski: scaling laws from the growth of the joint entropy (Hilberg's hypothesis) | `shared_power_le` | the exponent in the memory for texts with any dependence, used by a power law. The exponent in the data is not proved for them |
| Xu et al., Theorem 4.1: recovery of one rule and memory for facts share a budget for the information about the sample | `shared_price_le`, `jointEntropy_sub_le` | a different statement: many rules at different frequencies, with the number of states as the limit. Print also covers hallucination, which is absent here |
| Kwa et al., Theorem 1: under a heavy-tailed reference the mean can be made large at any small relative entropy | `pair_new_le` | the step for one event, with an explicit bound, on finitely many outputs. The limit for heavy tails is not stated here |
| Souly et al.: 250 documents are enough for models from 600M to 13B parameters, also with half or double the data for the two smaller sizes | `isLeast_of_copies`, `copies_le`; the formula in `copies_mul` | not explained by these statements: a limit on memory alone gives a number that grows with the data at a fixed size. Print uses distinct documents with one trigger, modelled here as copies of one text; priced as a shared rule the threshold is still linear in the data |

`memory_price_le` with `price_attained` is for facts used at different frequencies. The argument is the duality of a linear program with one constraint for each set of facts. `factEnergy_sub_le` gives the free energy
as a limit for a small memory, and `MemoryPrice` has the worth of memory and of use.

## Named and not formalized

- **Real weights with a fixed network.** P. Bartlett, N. Harvey, C. Liaw and A. Mehrabian, *Nearly-tight VC-dimension and pseudodimension bounds for piecewise linear neural networks* (JMLR 20, 2019): of order
  `W L log W` for `W` weights and `L` layers.
- **Learning curves.** M. Hutter, *Learning curve theory* (2021), section 3: if use falls like `k ^ -(α + 1)`, the error of a learner that memorizes falls like `n ^ (-α / (α + 1))`. This is the exponent of `data_power_law_le`,
  with `α + 1` written as `α`; with `data_le` it bounds every learner from below. The constant and the variance in print are not formalized.
- **Universal hosts.** Qiu et al., Theorem 3.1, and Liu, Andoni and Hsu, Theorem 3.1.
