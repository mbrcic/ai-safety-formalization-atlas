# Shared rules, untrained skills, and dual-use limits

Rows `LAND-SHARED-RULE-CAPACITY-001` and `LAND-UNTRAINED-SKILL-001`, module `AISafetyAtlas.Learning.SharedRuleCapacity`; rows `LAND-DUAL-USE-MONITOR-001` and `LAND-NEUTRAL-SAFETY-001`, module `AISafetyAtlas.Control.DualUseLimits`. They build on the rows in
[capacity-and-scaling.md](capacity-and-scaling.md). All rows are `RELATED` and do not count toward headline coverage. The hashes of the files that were read are in `source_catalog`. All were read as text, so formulas should be compared with the pages
before they are quoted.

| Printed | Here | Relation |
|---|---|---|
| Xu et al., Theorem 4.1: recovery of one rule and memory for facts share a budget for the information about the sample | `shared_rule_price_le` | a different statement: many rules needed by overlapping tasks, with the number of states as the limit. Print also covers hallucination, which is absent here |
| Ren et al.: many safety benchmarks have a high Spearman correlation with capability, over models | `capability_neutral_safety_le` | not a statement of the source. The correlation here is over the outputs of one model |

Results that the proofs use or extend:

- F. Chung, R. Graham, P. Frankl and J. Shearer, *Some intersection theorems for ordered sets and graphs* (Journal of Combinatorial Theory A 43, 1986), inequality (22) in the proof of the Product Theorem. `weighted_shearer_condEntropy` has weights and conditional entropies.
- D. Blackwell, *Equivalent comparisons of experiments* (1953), for the comparison of signals by their loss in all tasks.
- The limit for neutral safety is a projection with the Cauchy-Schwarz inequality.
