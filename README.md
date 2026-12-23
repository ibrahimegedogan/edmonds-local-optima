[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25579524.svg)](https://doi.org/10.5281/zenodo.25579524)

# Minimum-size k-maximal matchings

How small can a $k$-maximal matching be? These notes and Lean 4 proofs study this question from [David Manlove's 1998 thesis](https://theses.gla.ac.uk/536/) (§5.3.6, p. 92; [British Library record](https://ethos.bl.uk/concern/thesis_or_dissertations/264259)), also stated in his [technical report](https://www.dcs.gla.ac.uk/~davidm/pubs/6525.pdf#page=8) (§5, p. 8).

A matching is $k$-maximal if every augmenting path uses more than $k$ new edges. Write $\beta_k(G)$ for the minimum size of such a matching and $\nu(G)$ for the maximum matching size.

On bipartite graphs with a perfect matching, deciding whether $\beta_k(G) < \nu(G)$ takes polynomial time for $k=1,2$ and is NP-complete for every fixed $k \ge 3$. The notes also cover sparse, planar and non-bipartite graphs.

At the other end, set $k = \nu(G) - c$. For every fixed $c \ge 1$, both $\beta_k(G) < \nu(G)$ and $\beta_k(G) \le b$ can be decided in polynomial time on all finite simple graphs. The exponent depends on $c$.

## Reports and Lean proofs

The seven libraries contain 196 modules and 1,800 theorems.

| Report | Lean library | Modules | Theorems |
|---|---|---:|---:|
| [The transition from $k=2$ to $k=3$](matching_note.md) | [Matching](lean/README.md) | 14 | 271 |
| [Surplus bounds and sparse graphs](frontiers/report.md) | [Frontiers](lean/README_FRONTIERS.md) | 12 | 149 |
| [Augmenting paths in planar graphs](nonbipartite/report.md) | [Blossom](nonbipartite/lean/README.md), [Section7](nonbipartite/lean/Section7/README.md) | 25 | 207 |
| [Bipartite graphs and the case $c=1$](top_end/report.md) | [TopEnd](top_end/lean/README.md) | 20 | 200 |
| [General graphs at $c=2$](top_end_general/report.md) | [TopEndGeneral](top_end_general/lean/README.md) | 45 | 486 |
| [General graphs for fixed $c$](top_end_c3/report.md) | [TopEndC3](top_end_c3/lean/README.md) | 80 | 487 |

## Graph theory in Lean

These files use `TopEnd.Edges V` in place of Mathlib's `SimpleGraph`. A simple graph is a finite set of edges, each a two-element `Finset V`.

| Theorem | Statement | Source |
|---|---|---|
| `General.edmondsIntegral` | Integrality of the perfect matching polytope | [top_end_general/lean/Edmonds.lean](top_end_general/lean/Edmonds.lean#L122) |
| `General.tutteBerge` | Tutte–Berge formula | [top_end_general/lean/GallaiEdmonds.lean](top_end_general/lean/GallaiEdmonds.lean#L509) |
| `General.gallaiFC` | Each component of the Gallai–Edmonds $D$ set is factor-critical | [top_end_general/lean/GallaiEdmonds.lean](top_end_general/lean/GallaiEdmonds.lean#L374) |
| `C3.brickNoTight` | Bricks have no nontrivial tight cuts | [top_end_c3/lean/BrickCuts.lean](top_end_c3/lean/BrickCuts.lean#L80) |
| `C3.coneSharp` | The cone bound $p(2h+1)$ is sharp for odd $p$ and $h \ge 1$ | [top_end_c3/lean/Arms.lean](top_end_c3/lean/Arms.lean#L293) |
| `C3.cutwidthGeneral` | Bounded cutwidth of allowed edges in elementary graphs with a near-perfect matching of bounded score | [top_end_c3/lean/GeneralChain.lean](top_end_c3/lean/GeneralChain.lean#L101) |

## Verification

Run these commands from the repository root. The first needs only Python 3.11+ (or 3.10 with `tomli`). For the full check, install `elan` to use the [pinned Lean toolchain](lean/lean-toolchain).

```sh
python verify_all.py --static-only
cd lean && lake exe cache get && cd ..
python verify_all.py
```

For the optional Python solvers and SAT checks, run `pip install -r requirements.txt`.

I started this project out of curiosity. OpenAI Codex wrote most of the notes and proofs under my direction. This is not a peer-reviewed paper. Lean 4's kernel checks the 1,800 theorems, all proved without `sorry` and with axioms drawn only from `{propext, Classical.choice, Quot.sound}`. The full check replays each module with `LeanChecker`. Equivalence with the Python solvers, word-RAM running times, geometric planarity, SAT proofs and questions of priority in the literature are outside Lean.

Licensed under [Apache-2.0](LICENSE).
