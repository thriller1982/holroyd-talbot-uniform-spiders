# Review of the uniform-arm spider result

## Mathematical and formal scope

The main Lean theorem is `Uniform.graph_holroydTalbot`. Its graph is the actual tree with one shared centre and paths of equal positive edge length. Independence uses the graph adjacency, and `InRange` is expressed in terms of every maximal independent set. `Uniform.minimumRank_exact` proves that this is precisely the non-strict range in the manuscript. Non-vacuous positive ranks include the critical endpoint; the one-arm centre as a second leaf is not excluded.

`Uniform.graph_leaf_star_attains` treats the actual leaf star as an intersecting rank family and shows that it is at least as large as every vertex star. `Uniform.LeafFormula.leaf_star_formula` uses the ordinary convolution coefficients of actual path independence polynomials, with the negative-degree term set to zero. It gives the displayed formula for each arm-end leaf at arm length at least two; the one-arm centre has the same count by path reversal.

## Delicate steps

- The low-rank paired endpoint comparison is the result of Nagy. The complement comparison handles high layers separately; a high layer is not falsely assigned the low-layer circle bound.
- `Uniform.CentrePacking.long_family_to_centre_erased` moves directly from the actual graph family to the centre-erased weighted traces, with weights taken over original independent sets.
- `Uniform.DepthEightJoint.depth8_joint_card` derives the three incidence streams and their shared bound from the actual graph. The masked trace layer and the prefix rotation preserve the projected meaning of each move. `Uniform.DepthEightFinish.depth_eight_star_bound` covers the critical rank and any leaf without separating the two streams into cases for which independent row bounds would fail.
- The seven-vertex path forest statement remains conditional at its highest ranks. No result is claimed for arbitrary unequal-arm spiders, the equivalence in the survey question, or strict extremizer uniqueness.
- `Uniform.Regression` contains applicable and excluded ranks around a critical endpoint. The independent enumeration checks small graphs directly by adjacency. Numerical corroboration is not used as a proof of the unbounded theorem.

## Documentation and authorship

The two papers were typeset offline and their final rendered pages visually checked. The public author identification is thriller1982 (ORCID 0009-0005-9968-512X); the prose and Lean declarations distinguish machine verification from literature and editorial judgments. The proof, code and article development used AI assistance. This review is not an independent peer review.

See the dated [literature audit](LITERATURE-AUDIT.md) and [build report](BUILD-RESULTS.md). No absolute priority statement is made.
