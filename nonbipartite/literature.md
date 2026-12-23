# Literature screen for simple augmentation in planar PM graphs

The [report](report.md) uses classical matching and treewidth results. I did not locate a direct treatment of both fixed-budget planar decision problems in the searches below. This is a targeted screen. Index coverage, terminology, and the limits of title and abstract searches leave priority unresolved.

## What existing results supply

**The decision threshold.** Dean, Hedetniemi, Hedetniemi, Lewis and McRae, [Matchability and k-maximal matchings](https://doi.org/10.1016/j.dam.2010.09.006), Discrete Applied Mathematics 159 (2011), study matchability and minimum sizes of matchings admitting no short augmentations. Their supplied-size hardness at budget two is compatible with a polynomial test at deficiency one. The paper's [author copy](https://people.computing.clemson.edu/~bcdean/matchability.pdf) gives the bipartite size question. [Finding One Local Optimum Is Easy — But What about Two?](https://arxiv.org/abs/2507.07524) studies multiplicity of local optima. Two distinct maximum matchings can already give multiplicity in the absence of a nonmaximum witness. [On two extensions of equimatchable graphs](https://arxiv.org/abs/1612.08531) concerns equimatchability and matching gaps. The hard direction in §3 relies on the project's [baseline](../matching_note.md) and [prescribed-pair theorem](../frontiers/report.md), not a claimed inference from supplied-size hardness.

**Exposed vertices and blossoms.** The [Gallai–Edmonds structure theorem](https://www.kth.se/social/files/568a45dbf2765427a45255e2/GallaiEdmonds.pdf) includes internal perfect matching on the residual set. The [Illinois combinatorial optimization notes, chapter 9](https://courses.physics.illinois.edu/cs586/sp2022/main.pdf#page=109) give the alternating-path characterization of exposability. The prefix flip in §1 is an elementary use of that characterization. Restricting the actual *family of simple augmentations*, then quantifying over completions and testing a radius ball, gives the unrestricted algorithm. [NetworkX's general weighted matching implementation](https://networkx.org/documentation/stable/_modules/networkx/algorithms/matching.html) documents the blossom method and cubic worst-case bound used for the conservative running-time estimate.

**Planar width and logical tests.** Dujmović, Morin and Wood, [Layered Separators in Minor-Closed Graph Classes with Applications](https://arxiv.org/abs/1306.1595), give a [radius bound via root paths in bags](https://arxiv.org/pdf/1306.1595#page=14). Three paths sharing a root and of length at most d use at most 3d+1 vertices. [Bodlaender's decomposition algorithm](https://doi.org/10.1137/S0097539793251219) handles fixed width. [Courcelle's MSO₂ treatment](https://arxiv.org/abs/1511.08605) and [the model-checking framework of Kneis, Langer and Rossmanith](https://tcs.rwth-aachen.de/users/langer/pub/courcelle-game-theory.pdf) give background for the finite-state approach. The report also spells out how the implemented dynamic program preserves simplicity.

**Short-path constraints.** Kolman, [On Algorithms for L-bounded Cut Problem](https://arxiv.org/abs/1705.02390), proves planar fixed-parameter tractability for blocking short paths. A short-path region alone does not solve the matching problem, since every outside vertex still needs a mate. The contact lemma and completion tables in §6 address precisely that requirement. Searches for “short paths”, “torso” and planar graphs also returned work on [low-treewidth pattern covering](https://doi.org/10.1137/19M1262504). A cover in which individual small patterns survive is different from preserving all matching choices and ruling out every short augmentation at once.

**Terminal behavior.** Eppstein and Vazirani, [NC Algorithms for Computing a Perfect Matching and a Maximum Flow in One-Crossing-Minor-Free Graphs](https://arxiv.org/abs/1802.00084), use matching mimicking networks. [Eppstein's discussion](https://11011110.github.io/blog/2019/05/25/more-matching-mimicking.html) also describes the terminal-subset model. Section 7 asks about the treewidth of *any graph* preserving the exact feasible subsets. It imposes no computational or planar restriction on the replacement. A lower bound for this representation leaves open other encodings. The example itself has an easy counting rule. Kuo's [graphical condensation paper](https://arxiv.org/abs/math/0304090) provides background on relations among planar matching counts. Neither the contact proof nor the lower bound assumes a crossover theorem for arbitrary non-bipartite support relations.

**Extendability.** Plummer, [On n-extendable graphs](https://www.sciencedirect.com/science/article/pii/0012365X80900370), defines the matching-extension condition used in §8. The question tested here is whether that condition controls the minimum number of new edges in a PM relative to every near-perfect matching. The eight-vertex example is independently certified by three displayed PMs.

## Searches and limits

[search.py](search.py) sends public keyword queries to OpenAlex and zbMATH and records up to 15 results per query. The [saved log](search.log) preserves titles, identifiers, reported totals and errors. Run `python -B search.py` with network access to repeat the metadata search. Counts may change. OpenAlex reported the following totals.

| Terms combined | OpenAlex | zbMATH |
|---|---:|---:|
| “k-maximal matchings” and “planar” | 3 | HTTP 404 |
| “k-maximal matchings” and “Gallai-Edmonds” | 0 | HTTP 404 |
| “shortest augmenting path” and “extendable graphs” | 14 | HTTP 404 |
| “k-maximal matching”, “perfect matching” and “planar” | 1 | HTTP 404 |
| “Gallai-Edmonds”, “shortest augmenting path” and “planar graphs” | 1 | HTTP 404 |
| “matching mimicking networks” and “planar” | 4 | 1 |
| “short paths”, “torso” and “planar graphs” | 11 | HTTP 404 |
| “k-maximal matchings” | 14 | 1 |

The six HTTP 404 responses are unavailable searches. They contribute no negative evidence. The successful zbMATH records were [Zbl 07362094](https://zbmath.org/07362094) and [Zbl 05836565](https://zbmath.org/05836565). Many OpenAlex hits use unrelated meanings of matching or of an extendable graph.

I also searched arXiv and the web using combinations of k-maximal matchings, Gallai–Edmonds, shortest augmenting paths, planar PM, matching mimicking networks, treewidth lower bounds, length-bounded cuts and matching extendability. The linked papers above are the closest useful inputs from those searches. I did not establish a first-publication date for the contact lemma, the terminal lower bound, the minimal walk examples or the extendability family. No claim of novelty follows from these searches.

