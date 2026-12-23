# Matching Local Optima: Complexity Thresholds & Lean 4 Formalization

A self-contained research archive and **1,800-theorem Lean 4 formalization** investigating minimum-size $k$-maximal matchings across both ends of [David Manlove's (1998) local-optima hierarchy](https://theses.gla.ac.uk/536/1/1998manlovephd.pdf#page=103).

> **Transparency & status:** This repository is a curiosity-driven open research archive rather than a peer-reviewed journal submission. Its mathematical exploration, adversarial SAT/enumeration verification, and Lean 4 formalizations were developed through an AI-assisted workflow with independent kernel checking (`LeanChecker`). All 1,800 Lean 4 theorems compile with **0 `sorry`**, **0 warnings**, and rely strictly on Lean's three standard classical axioms (`propext`, `Classical.choice`, `Quot.sound`). See [Trust boundary](#trust-boundary) below.

---

## Main Results

Let $G$ be a finite simple graph with matching number $\nu(G)$. A matching $M$ is **$k$-maximal** if it admits no augmenting path using at most $k$ new edges (length $\le 2k-1$), and $\beta_k(G)$ denotes the minimum cardinality of a $k$-maximal matching.

The two ends of the hierarchy turn out to be sharply **asymmetric**:

- **Bottom end (fixed $k \ge 1$):**
  - On bipartite graphs with a perfect matching ($n$ vertices per side), deciding whether a nonmaximum $k$-maximal matching exists ($\beta_k < n$) is in **$\mathbf{P}$ for $k \in \{1, 2\}$** and **NP-complete for every fixed $k \ge 3$**, even when every partial matching of size $\le \lfloor \alpha n \rfloor$ extends to a perfect matching ($0 < \alpha < 1/k$), and even at the exact zero-slack surplus wall.
  - A two-edge private-path identity $\beta_{k+1}(H) = |L| + \beta_k(G)$ settles Manlove's fixed-$k$ bipartite conjecture directly from $k = 2$, and extends to planar subcubic $C_4$-free bipartite graphs and co-bipartite $b$-coloring gaps ($\chi_b - \chi$).
  - On **planar general graphs** (including non-bipartite graphs with blossoms), the non-leakage of Gallai–Edmonds blossoms yields **$\mathbf{P}$** for every fixed $k$ on planar PM graphs (and prescribed free pairs on all planar graphs), whereas 2-degenerate / arboricity-2 / $K_{3,3}$-free PM graphs remain **NP-complete** for $k \ge 4$.
- **Top end (fixed co-budget $c \ge 1$, radius $r = \nu(G) - c$):**
  - **Every fixed $c \ge 1$ is in deterministic polynomial time ($\mathbf{P}$, i.e., $\mathbf{XP}$ in $c$) on ALL finite simple graphs**, including non-bipartite graphs and arbitrary deficiency (and **$\mathbf{FPT}$ in $c$** on bipartite graphs).
  - At $c = 2$, split-free positive bricks have order $\le 8$ (split-free elementary pieces $\le 10$). At $c = 3$, **general positive bricks have unbounded order** (explicit infinite strip of order $2k + 10$), yet **planar / $K_{3,3}$-subdivision-free positive bricks remain bounded** (explicit $K_{3,3}$ topological subdivision forced above order $8430$ from the rational dual, sharpened to $198$ via half-integral duals in the report).
  - The engine behind arbitrary fixed $c$ is a **dual-tree metric clipping theorem**: on Edmonds' laminar matching dual tree, edges cannot span distance $> 2(c-1)$ between low points, forcing **bounded allowed cutwidth** on every positive elementary component even when bricks grow unboundedly.
  - When $c$ is supplied as input, the problem becomes **NP-complete even on bricks**. On bipartite graphs, the analogous top-end independent-set problem $\beta_{0,\alpha-c}^-$ is **$\mathbf{co\text{-}W[1]}$-complete** in $c$.

---

## Repository Map & Lean 4 Inventory (1,800 Verified Theorems)

| Pillar | Scope | Mathematical Report | Lean 4 Library | Modules | Verified Theorems |
|---|---|---|---|---:|---:|
| **1. Base Dichotomy & Manlove's Conjecture** | Private-path identity, PM $k=2 \to 3$ dichotomy, extendability, planar subcubic $C_4$-free, co-bipartite $b$-coloring | [matching_note.md](matching_note.md) · [priority/audit.md](priority/audit.md) | [lean/](lean/README.md) (`Matching`) | 14 | **271** |
| **2. Structural Frontiers** | Zero-slack surplus wall, planar bipartite PM $\in \mathbf{P}$, 2-degenerate / $K_{3,3}$-free $k \ge 4$ NP-complete, high girth $\in \mathbf{P}$ | [frontiers/report.md](frontiers/report.md) · [frontiers/sparse_addendum.md](frontiers/sparse_addendum.md) | [lean/Frontiers/](lean/README_FRONTIERS.md) (`Frontiers`) | 12 | **149** |
| **3. Non-Bipartite Blossoms & Split-Grid Lower Bound** | Gallai–Edmonds blossom non-leakage, planar general PM $\in \mathbf{P}$, mimicking-network treewidth $\ge m/4 - 1$, Plummer extendability | [nonbipartite/report.md](nonbipartite/report.md) | [nonbipartite/lean/](nonbipartite/lean/README.md) (`Blossom` + `Section7`) | 25 | **207** |
| **4. Top End ($c=1$, Bipartite FPT, Independent Sets)** | General $c=1 \in \mathbf{P}$, bipartite matching $\mathbf{FPT}(c)$, planar flexible obstruction at $c=2$, bipartite IS $\mathbf{co\text{-}W[1]}$-complete | [top_end/report.md](top_end/report.md) | [top_end/lean/](top_end/lean/README.md) (`TopEnd`) | 20 | **200** |
| **5. General Graphs at $c = 2$ & Edmonds' Polytope** | Edmonds PM polytope integrality from scratch, brick order $\le 8$, sharp slice $\le 10$, sharp 5-port & 9-vertex bounds, global $c=2 \in \mathbf{P}$ | [top_end_general/report.md](top_end_general/report.md) | [top_end_general/lean/](top_end_general/lean/README.md) (`TopEndGeneral`) | 45 | **486** |
| **6. Arbitrary Fixed $c \ge 1$ & Brick Structure** | Cone bound $p(2h+1)$, dual-tree metric clipping, bounded allowed cutwidth, exact crossing-set DP, global fixed-$c$ decision, infinite $c=3$ brick strip, $K_{3,3}$ brick ceiling ($8430$), variable-$c$ brick reduction | [top_end_c3/report.md](top_end_c3/report.md) | [top_end_c3/lean/](top_end_c3/lean/README.md) (`TopEndC3`) | 80 | **487** |
| **Total** | **All 6 pillars** | — | **7 Lean 4 libraries** | **196** | **1,800** |

---

## Reusable General Graph-Theory & Combinatorial Optimization Components (Apache-2.0)

Licensed under **Apache-2.0** for direct compatibility with Mathlib. Several self-contained classical theorems were proved from scratch inside this repository and may be useful independently of matching local optima:

1. **Edmonds' Perfect-Matching Polytope Integrality & Rational LP Duality**
   - [top_end_general/lean/PolytopeDual.lean](top_end_general/lean/PolytopeDual.lean): finite rational Fourier–Motzkin elimination, Farkas lemma, and strong LP duality (`General.rationalFarkas`, `General.rationalDuality`).
   - [top_end_general/lean/Laminar.lean](top_end_general/lean/Laminar.lean) & [FractionalSupport.lean](top_end_general/lean/FractionalSupport.lean): laminar odd-cut uncrossing and fractional-support perfect matchings.
   - [top_end_general/lean/Edmonds.lean](top_end_general/lean/Edmonds.lean): unconditional integrality of Edmonds' matching polytope on finite simple graphs (`General.edmondsIntegral`) and laminar dual certificates (`General.optimalLaminar` in [Certificates.lean](top_end_general/lean/Certificates.lean), generalized to arbitrary score $h$ in `C3.optimalLaminar`).
2. **Tutte–Berge Formula & Gallai–Edmonds Decomposition**
   - [top_end_general/lean/GallaiEdmonds.lean](top_end_general/lean/GallaiEdmonds.lean): `General.tutteBerge`, `General.gallaiFC`, `General.gallaiC`, `General.strictSurplus`, and odd-ear exposure bounds (`General.exposureLemma`).
3. **Carvalho–Lucchesi–Murty: Bricks Have No Nontrivial Tight Cuts**
   - [top_end_c3/lean/BrickCuts.lean](top_end_c3/lean/BrickCuts.lean) (via `BarrierFamily` $\to$ `StarShore`): `C3.brickNoTight` proves from scratch that no 3-connected bicritical simple graph admits a nontrivial tight odd cut.
4. **Factor-Critical Cone Bound & Dual-Tree Metric Clipping**
   - [top_end_c3/lean/Cone.lean](top_end_c3/lean/Cone.lean): universal-apex cone bound $|L| \le ph$, $|Q| \le p(2h+1)$ for factor-critical graphs (sharp for every odd $p$ and $h \ge 1$ in [Arms.lean](top_end_c3/lean/Arms.lean)).
   - [top_end_c3/lean/GeneralChain.lean](top_end_c3/lean/GeneralChain.lean): unconditional bounded-width closed odd-shore chains and bounded allowed cutwidth (`C3.boundedChain`, `C3.cutwidthGeneral`).

*(Note: The Lean proofs represent simple graphs as finite sets of 2-element `Finset V` edges (`TopEnd.Edges V`) rather than Mathlib's `SimpleGraph`, so porting into Mathlib requires a thin representation bridge.)*

---

## Reproducing Verification

### Lean 4 (all 1,800 theorems)

Requires [elan](https://github.com/leanprover/elan) with the pinned toolchain `leanprover/lean4:v4.37.0-rc1` (see `lean/lean-toolchain`) and Python 3.10+ (for Python 3.10, `pip install tomli`).

```bash
# 1. Fast static check (inventory + 0 forbidden tokens; no Lean installation required)
python verify_all.py --static-only

# 2. Fetch prebuilt Mathlib v4.37.0-rc1 cache once
cd lean && lake exe cache get && cd ..

# 3. Build all 7 Lean libraries, check all axioms, and run LeanChecker.replayFromImports on all 196 modules
python verify_all.py
```

### Python solvers & SAT verification scripts (optional)

Each research folder also includes standalone polynomial-time reference solvers (`top_end_general/poly.py`, `top_end_c3/poly.py`, `top_end/algorithms.py`) and independent unrestricted two-solver (`CaDiCaL` + `Glucose`) verification scripts.

```bash
pip install -r requirements.txt
python -B check_minimum.py
python -B top_end_c3/check_logs.py
```

---

## Trust Boundary

- **Verified by Lean 4 + `LeanChecker`:** All 1,800 theorems across 196 modules — including exact drop/budget decision equivalences (`C3.betaViaBoundedGeneral`), finite search-space and DP state-space cardinality bounds, Edmonds' PM polytope integrality, Gallai–Edmonds / Tutte–Berge, Carvalho–Lucchesi–Murty tight-cut exclusion, the infinite $c = 3$ brick strip (`C3.stripBrick`, `C3.stripScore`, `C3.stripNoOne`), the order-$8430$ $K_{3,3}$-subdivision brick theorem (`C3.brickSubdivision`), and the variable-$c$ Balanced Biclique brick reduction (`C3.brickReductionIff`). Every declaration depends strictly on a subset of `{propext, Classical.choice, Quot.sound}`.
- **Outside Lean's formal scope:** Agreement with the executable Python solvers (`poly.py`), word-RAM running-time bounds (the fixed-$c$ general-graph exponents are theoretical $\mathbf{XP}$ bounds, not practical speed estimates), formal complexity-class encodings (e.g. NP-completeness of Balanced Biclique), Kuratowski/geometric planarity, independent SAT proof certificates, and historical literature priority claims (which are documented separately in each folder's `literature.md` / `priority/audit.md`).

---

## License

Licensed under the [Apache License 2.0](LICENSE).
