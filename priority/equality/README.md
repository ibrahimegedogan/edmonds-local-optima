# Equality of the b-chromatic and chromatic numbers on co-bipartite graphs

**Literature and proof audit · 22 December 2026**  
[Research note](../../matching_note.md) · [Search record](#search-record) · [Checks](#reproducible-checks)

**Verdict.** I found no counterexample or logical break in the reduction. I found an earlier proof of the general equality theorem. The narrower contribution worth asking about is coNP-completeness for a **single co-bipartite graph**, even when the gap is at most one. I found no earlier proof of that restriction in the material checked. The search cannot establish priority.

Write H for the input, G for its bipartite complement and N for the number of vertices. A b-coloring is a proper coloring with a representative in each color that sees every other color. The largest possible color count is χ<sub>b</sub>. Let ν be the maximum matching size of G and β₂ the minimum size of a matching with no augmenting path of length one or three. By [Bonomo et al., Lemma 2](https://www.dim.uchile.cl/~mstein/b-colo.pdf#page=4), the gap is

**χ<sub>b</sub>(H) − χ(H) = (N − β₂(G)) − (N − ν(G)) = ν(G) − β₂(G).**

Thus equality asks whether **every** such matching is maximum. Its complement asks for **one** deficient witness. An arbitrary input bound for β₂ allows much larger deficiencies. The fixed threshold here is ν − 1.

## What was already proved

**Sampaio, 2012.** The decisive reference is Leonardo Sampaio Rocha, [*Algorithmic aspects of graph colouring heuristics*, §6.1, printed p. 72](https://theses.hal.science/tel-00759408/file/AlgorithmicAspectsGraphColouring.pdf#page=77), in the paragraph comparing χ<sub>b</sub> and χ. Take c = 1. [Silva’s 2023 thesis, p. 22](https://repositorio.ufc.br/bitstream/riufc/74507/3/2023_tese_jcfsilva.pdf#page=22) independently credits Sampaio with equality on general graphs. Only the case c = 1 is needed here.

The source asks whether a bipartite F attains Δ(F) + 1 colors, an NP-complete problem of [Kratochvíl, Tuza and Voigt](https://doi.org/10.1007/3-540-36379-3_27). We may assume Δ ≥ 2 since smaller degrees are trivial. Sampaio adds a disjoint clique of order Δ. The union has chromatic number Δ and b-chromatic number at most Δ + 1 by degree. At Δ + 1 colors no clique vertex can represent any color, so all representatives and all their witnesses must be in F. Conversely a b-coloring of F with Δ + 1 colors extends by coloring the clique with Δ of them.

Two consequences follow from inspecting this construction. Both summands are perfect, hence so is the union. The gap is already zero or one. **Neither perfectness nor that promise alone is a new restriction here.** However, two nonadjacent vertices of F together with one clique vertex form an independent triple. This is impossible in a graph partitioned into two cliques. The thesis construction does not give the desired graph class. A perfect graph and a graph whose complement has a perfect matching are distinct conditions.

**The earlier co-bipartite problem.** [Kouider and Zaker, Theorem 3](https://arxiv.org/pdf/math/0506167#page=7) give a partition description using anti-matchings and an upper bound. [Sampaio, §4.5, Problem 4.1, printed p. 52](https://theses.hal.science/tel-00759408/file/AlgorithmicAspectsGraphColouring.pdf#page=57) asks for an algorithm on co-bipartite graphs when the color target is supplied. [Bonomo et al., Theorem 7](https://www.dim.uchile.cl/~mstein/b-colo.pdf#page=6) settle that problem. The following calculations check whether their proof or the older matching proof also settles equality.

## What the older reductions actually encode

### Bonomo et al. and the later four-cycle-free observation

For a bipartite input F with m edges write J for the output bipartite graph before complementation. [The end of Theorem 7, printed p. 296](https://www.dim.uchile.cl/~mstein/b-colo.pdf#page=8) gives β₂(J) = 3m + β₁(F), where β₁ is minimum maximal matching size. We also need ν(J).

Every edge gadget consists of two four-edge paths starting at the old endpoints, with an edge joining the first new vertices. Four internal edges can be chosen independently in each gadget. Five would require a perfect matching on its ten vertices. On each arm the leaf forces positions 4 and 3 to pair, and position 2 must then pair with 1. Both original endpoints are left out. Thus at most four edges can be taken in any one gadget, even allowing shared endpoints. Summing over the disjoint edge sets gives ν(J) = 4m.

Consequently **the gap is m − β₁(F)**. It vanishes exactly when the source edges are pairwise disjoint. In that case every maximal matching contains every edge. If two meet, even a maximum matching has fewer than m edges. Testing equality on these outputs is easy regardless of the input threshold. This calculation is ours, using their published identity.

[Ahn et al., extended Lemma 8](https://arxiv.org/pdf/2603.26214#page=7) and [Mendoza Granada, Glasgow PhD thesis, §5.3, Lemma 5.3.1, printed p. 76](https://theses.gla.ac.uk/86443/3/2026MendozaGranadaPhD.pdf#page=87) explicitly reuse this edge construction to obtain 2P₂-free co-bipartite graphs. The same calculation applies. The separate planar, subcubic, four-cycle-free conclusion on page 8 of the note also concerns a supplied target. No planar restriction is claimed for equality.

### Dean et al. from Exact Cover by 3-Sets

In [Dean et al., Theorem 3, pp. 6–7 of the author PDF](https://people.computing.clemson.edu/~bcdean/matchability.pdf#page=6), take 3q elements and m triples. The left side consists of the xᵢ, aⱼ and cⱼ. Match all xᵢ to yᵢ, and for each j use aⱼbⱼ and the edge from cⱼ to its first port. This saturates the left side, giving ν = 3q + 2m. Their target 2q + 2m asks for a deficiency of q.

For any **one** triple j, replace its two local edges and the three corresponding element edges by bⱼcⱼ and its three incidence edges. The size drops by one. The only free left vertex is aⱼ. Its only neighbor bⱼ is matched to cⱼ, and all three ports of cⱼ are matched. No length-one or length-three augmentation is possible. Thus every nonempty family already gives a positive gap, including NO instances. The exact-cover distinction disappears at deficiency one.

### Other possible collisions

| Lead | Why it matters |
|---|---|
| [Hoàng, Maffray and Mechebbek on b-perfect graphs](https://arxiv.org/abs/1004.5306) | They require equality on **every induced subgraph**. The example below separates these properties within co-bipartite graphs. |
| [Ahn et al., definitions on p. 3](https://arxiv.org/pdf/2603.26214#page=3), [Jaffke and Lima, MFCS 2019](https://doi.org/10.4230/LIPIcs.MFCS.2019.34) | The target is specified by a degree upper bound or a distance below it. The degree calculation below checks the possible overlap directly. |
| [Silva, Chapter 4 and Problem 5.0.3](https://repositorio.ufc.br/bitstream/riufc/74507/3/2023_tese_jcfsilva.pdf), [Zaker on z-coloring](https://arxiv.org/pdf/2302.01306#page=15) | Comparisons for b-Grundy or z-coloring have extra requirements on the coloring. They cannot be substituted for ordinary b-coloring without a proof. |
| [Deniz et al. on the matching gap](https://arxiv.org/abs/1612.08531) | Their minimum ranges over maximal matchings, allowing three-edge augmentations. Our minimum forbids those as well. |
| [Kobayashi, Kurita and Yamaguchi, Theorem 5](https://arxiv.org/pdf/2507.07524#page=9) | Two different local optima may have equal size, for example two perfect matchings in a four-cycle. |
| [Zaker on improved bounds](https://arxiv.org/abs/2606.07461), [Balabán on feedback edges](https://doi.org/10.4230/LIPIcs.MFCS.2026.36) | Upper bounds and structural parameterizations provide useful comparisons. I found no resolution of the restricted equality question in these sources. |

**A separation from b-perfection.** Take G₀ = P₆. Matching the second and fourth edges of the path leaves only a length-five augmentation, so its complement has χ = 3 and χ<sub>b</sub> = 4. A smaller maximal matching is impossible since a single edge meets at most three of the five edges, counting itself. Add a row and column to G₀, each adjacent to the entire opposite side including one another. G₁ has a perfect matching of size four and minimum degree at least two. If a deficient 2-maximal matching existed, pick a free row and free column. Their neighbors are all matched. At least two matched edges meet each neighborhood among at most three matched edges, so some edge meets both. This gives a three-edge augmentation. The complement of G₁ therefore has equality at four yet contains the complement of G₀ as an induced subgraph.

## Independent proof in coloring language

This argument bypasses the matching correspondence, shortest-augmentation monotonicity and the algorithm on page 2. It uses only the definition of a b-vertex and the fact that a color meets each clique at most once.

**Input.** Use Balanced Complete Bipartite Subgraph, [Garey and Johnson, GT24](https://perso.limos.fr/~palafour/PAPERS/PDF/Garey-Johnson79.pdf#page=104), also described in [Peeters, introduction](https://pure.uvt.nl/ws/portalfiles/portal/535705/789.pdf#page=1). Given an h × h binary matrix A and 1 ≤ p ≤ h, seek p rows and p columns with all p² entries equal to one. Padding a smaller side with isolated vertices preserves every positive target. We can insist on p ≥ 2 by mapping trivial cases to fixed YES and NO boards. The target p varies with the instance even though the requested color gap is fixed at one.

**Construct H directly.** Its row clique L has 2h + 1 vertices and its column clique R has M = 2h + p. Use h data rows, h further rows U and one special row x. Split the columns into B, D and Q of respective sizes h, h and p. The table gives **adjacency in H**. A one means an edge. Page 7 describes the complementary bipartite graph G, so the entries there are reversed.

| Row group | B | D | Q |
|---|---|---|---|
| x | All | All | None |
| Data | A | None | None |
| U | None | None | None |

There are 4h + p + 1 vertices and construction takes O(h²) time. Use M distinct colors on R. Pair x with one Q, data rows bijectively with D, and U bijectively with B. All pairs are nonedges. The clique R gives the opposite bound, so χ(H) = M. Every color in this coloring has a representative in R.

**Force the singleton colors.** Suppose a b-coloring uses M + a colors, a ≥ 1. The M vertices of R have distinct colors. Exactly a rows and p − 1 + a columns are singleton color classes. In particular there is at least one on each side. Every row singleton must see every column singleton, since each is its own color’s only representative.

1. No row of U can be a singleton because it misses all columns.
2. Suppose a data row is a singleton. All h vertices of D must then be paired because none sees that row. Vertex x cannot pair with D, and there are at most h − 1 other data rows. Some D must therefore pair with U. The D endpoint misses the data singleton and the U endpoint misses each column singleton. Neither can represent the pair. This is impossible even if several data rows were singletons.
3. Thus x is the only row singleton, so a = 1 and there are exactly p column singletons. Every Q vertex must pair, since x misses Q. A Q endpoint cannot represent its color because it misses x. Its row mate must see all p column singletons and hence must be a data row. These p distinct data rows have neighbors across the partition only in B. The p singleton columns belong to B and form an all-ones square with those rows.

**Build a coloring from a square.** Make x and the p chosen vertices of B singleton colors. Pair the p chosen rows bijectively with Q, pair the other h − p data rows into D, then pair U with the p unused D and h − p remaining B. These are all nonedges between cliques. Each vertex sees every other color occurring in its own clique. The singleton colors see one another. In each Q pair the data row sees every singleton column. In every other pair the column sees x. This supplies an explicit representative for every color, including when p = h and no unchosen data rows remain.

**Conclusion.** The b-chromatic number is M + 1 exactly for a YES board and M otherwise. The reduction sends YES to strict inequality. Thus strict inequality is NP-hard and equality coNP-hard. A b-coloring and a proper coloring with fewer colors certify strict inequality in polynomial time. This is sufficient because every minimum proper coloring is a b-coloring. Otherwise each vertex in an unrepresented color can be reassigned independently to a missing color, contradicting minimality. Equivalently one can compute χ by bipartite matching. No assumption about a gap-free b-spectrum is needed.

## Attempts to break the reduction

| Possible failure | Check |
|---|---|
| A free data row can avoid the obstruction by leaving D unused. | In G, a free D gives a one-edge augmentation from that row. Covering all D requires a universal mate. The free data row, that D, its mate and any free column are four distinct vertices giving a three-edge augmentation. |
| A free x can coexist with an unmatched Q or a Q matched to U. | The former gives a one-edge augmentation. The latter gives a three-edge augmentation from x through that matched edge to any free column. Both exclusions are explicit in the revised note. |
| A deficient matching might leave several rows free, producing a larger gap on NO instances. | Both proofs force x to be the sole free row. They start from an arbitrary deficient witness, with no prior assumption on the size. |
| A YES coloring might have a color with no representative. | Representatives for all four types of color are given above. In particular a Q pair relies on its data vertex, and a D–U pair relies on its D vertex. |
| The graph might secretly have a perfect matching in its complement. | The baseline coloring pairs every row. In G, ν = 2h + 1 and N − 2ν = p − 1. For p ≥ 2 this is positive. The case p = 1 is easy. Adding p − 1 isolated rows to G balances the parts but leaves both matching sizes unchanged. |
| The source may require a supplied threshold that defeats the claim. | Only p varies. The output has χ = M and χ<sub>b</sub> in {M, M + 1}. The decision problem takes H alone. |
| A degree-bound algorithm for tight graphs might apply. | The output is never tight under the definition in [Ahn et al., p. 3](https://arxiv.org/pdf/2603.26214#page=3). The calculation follows. |

### An additional check using the m-degree

Let m(H) be the largest t for which at least t vertices have degree ≥ t − 1. Write rᵢ and cⱼ for row and column sums in A. The degrees are 4h for x, 2h + rᵢ for a data row, 2h for U, M + cⱼ for B, M for D and M − 1 for Q.

The clique gives m(H) ≥ M. Only x, data and B could reach M + 1 in degree. There are at most 2h + 1 such vertices, fewer than M + 2. Hence m(H) ≤ M + 1. Exactly 2h + 1 vertices from x, B and D already have degree ≥ M. Therefore **m(H) = M + 1 exactly when at least p rows have at least p ones each**. Vertex x always has degree exceeding m(H) − 1, ruling out tightness.

This gives an optional, polynomially checkable restriction. If fewer than p rows pass the count, the matrix is an immediate NO. Replace it with the fixed NO board with rows 110, 101, 011 and p = 2. This board passes the count but no two rows have two common ones. Consequently hardness survives even under **m(H) = χ(H) + 1**. On this subclass a positive gap is equivalent to attaining m(H). This observation is a deduction from the reduction, with no independent priority claim.

## Reproducible checks

Run from this directory with Python 3.10 or later and assertions enabled. These tests need only the standard library and no network.

~~~powershell
python -B verify_partitions.py
python -B check_precedents.py
python -B verify_counts.py
~~~

[verify_partitions.py](verify_partitions.py) constructs H directly. For every possible pair of singleton sets it checks all required singleton adjacencies. A remaining pair is admissible if it is nonadjacent and at least one endpoint sees all opposite singleton colors. A subset dynamic program tests whether these pairs partition the remaining vertices. It evaluates all matrices in parallel as bits in Python integers. No free vertex, matching size or role for x is presumed. The source is checked separately by intersecting every choice of p row masks. The test also computes m(H) directly from the degree list and compares it with the row-count formula.

| h | Distinct matrices | Matrix and target pairs | Gap zero | Gap one | Gap above one |
|---:|---:|---:|---:|---:|---:|
| 1 | 2 | 2 | 1 | 1 | 0 |
| 2 | 16 | 32 | 16 | 16 | 0 |
| 3 | 512 | 1,536 | 846 | 690 | 0 |
| 4 | 65,536 | 262,144 | 147,992 | 114,152 | 0 |
| **Total** | **66,066** | **263,714** | **148,855** | **114,859** | **0** |

All [ten parameter settings](partitions.csv) agreed with the predicted full b-spectrum. The total includes the 1,570 cases in the earlier [augmentation check](../check_deficiency.py). There were 197,648 cases with p ≥ 2. The last CSV column counts singleton-set pairs once per setting, since all matrices run together. The two tests share the mathematical construction, but the new checker does not import or use the matching code.

**Negative controls.** For h = p = 2 the checker correctly finds a false positive when one edge x–Q is added in H on the NO board 11 / 00. It also finds a false positive when one D is made adjacent to both data rows in H on the NO board 10 / 10. Each change is tested separately. These examples identify assumptions whose loss really does invalidate the argument. Neither change occurs in the original reduction.

[check_precedents.py](check_precedents.py) enumerates matchings of six small Bonomo outputs, four Dean outputs (including NO instances) and the two graphs separating equality from b-perfection. All checks passed. The general proofs above carry the conclusion beyond the tested sizes.

## Search record

I searched both the coloring and matching versions, variants of the name of the graph class, and comparisons with the clique number, since χ = ω on co-bipartite graphs. I also checked b-perfection, tightness, critical values, b-spectra, anti-matchings, maximum versus strongly maximal matchings, short augmenting paths, equal-size local optima and related line-graph terminology. The [selected query log](web_queries.csv) records 69 web queries including English, French, Portuguese and Spanish wording, plus 10 arXiv literature queries. Targeted title searches and checks of particular citations were additional.

| Index | Coverage of this follow-up | Evidence |
|---|---|---|
| OpenAlex | Seven completed title queries yielded 107 distinct work IDs. Four more title queries returned HTTP 429. Three separate pooled citation queries returned 122 distinct IDs. The union has 203 work IDs. | [Title queries](seeds_queries.csv), [records](seeds_records.csv), [first two citation groups](citing_queries.csv), [citing works](citing.csv), [third group](thesis_citing_queries.csv), [additional citing works](thesis_citing.csv) |
| zbMATH Open | 28 searches, including two successful retries, yielded 87 distinct IDs. Some titles were unavailable. | [Queries](zb_search.csv), [hits](zb_hits.csv), [retries](zb_retries.csv), [supplement 21](zb_supplement_21.csv), [supplement 25](zb_supplement_25.csv) |
| OpenCitations and Crossref | 12 DOI queries yielded 275 links to 206 distinct citing OMIDs. There were 197 distinct DOI strings with titles, including 95 recovered via Crossref. Ten distinct OMIDs had arXiv identifiers without DOIs. One OMID had two DOIs. Identifiers and versions need not correspond one-to-one. | [Queries](oc_log.csv), [links](oc_list.csv), [title lookup](doi_titles.csv) |

The OpenAlex groups include 14 works linked to Sampaio’s thesis record W413067559, 12 to Bonomo’s journal record W2170962268 and three to the Ahn record W7167092877. [verify_counts.py](verify_counts.py) checks these figures from the local snapshot. The earlier [matching audit](../audit.md) has its own overlapping counts. No totals across databases should be added. Titles and available indexed terms were used for screening. The comparisons above draw on the relevant primary passages. A record count is not a count of full papers read.

To refresh live records, run [search.py](search.py), [citation_links.py](citation_links.py), [thesis_links.py](thesis_links.py), [more_indexes.py](more_indexes.py) with arguments `zb oc`, then [crosscheck.py](crosscheck.py) in a **copy** of this directory. These scripts overwrite CSV files. A new snapshot may have different totals, query failures or retries.

**Limits and recommended wording.** Search rankings, incomplete citation links, unindexed theses and unpublished results can conceal prior work. The four failed title queries are recorded explicitly. No exhaustive MathSciNet or Google Scholar export and no expert confirmation were obtained. The appropriate inquiry is “Sampaio established coNP-completeness for general graphs. Do you know an earlier proof for co-bipartite graphs, even with gap at most one?” This is separate from the fixed-k matching conjecture in Manlove’s thesis. No message has been sent.
