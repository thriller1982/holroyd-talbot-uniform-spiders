# Build and verification results

Clean Windows verification on 2026-12-09:

| Check | Result |
| --- | --- |
| Lean toolchain | Lean 4.14.0, x86_64-w64-windows-gnu, commit `410fab728470`; only Init |
| Clean kernel run | 42 modules, `--trust=0 -j1 -M256`; 61.2 seconds including independent checks; peak 159 MiB |
| Axiom output | 53 reports, including `graph_holroydTalbot`, `graph_leaf_star_attains`, `minimumRank_exact`, and `leaf_star_formula`; only `propext`, `Classical.choice`, and `Quot.sound` |
| Proof controls | Critical depth-eight rank, excluded next ranks, a one-arm centre leaf, and an arithmetic obstruction to separate-state counting |
| Independent enumeration | 46 exact minimum-maximal ranks, 96 leaf-star formula ranks, 59 exact intersecting maxima, 0 capped clique searches |
| Papers | English 7 pages; Chinese 7 pages. Both compiled offline twice, checked for missing glyphs, overfull lines and references, and visually inspected page by page |

The verifier uses the configured local Lean bootstrap, an empty build path, and a single bounded process. The independent graph routine works from adjacency and compares size, rank and coefficient counts; it is not used in the Lean theorem. The Lean kernel checks the exact positive-arm, positive-length graph statement and the coefficient result. Literature comparison is covered separately in [LITERATURE-AUDIT.md](LITERATURE-AUDIT.md).
