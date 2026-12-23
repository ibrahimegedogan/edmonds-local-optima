# When is every k-maximal matching maximum?
! A complexity threshold for bipartite graphs with a perfect matching

A matching is **k-maximal** if it has no augmenting path with at most k new edges, or equivalently at most 2k − 1 edges in total. An improvement removes j − 1 matched edges and inserts j others for some 1 ≤ j ≤ k. The two definitions agree since any net gain of one contains an augmenting path in the symmetric difference.

> **Theorem.** Let G be bipartite with n ≥ 1 vertices on each side and a perfect matching. For fixed positive k, deciding whether a k-maximal matching of size below n exists is polynomial for k = 1, 2 and NP-complete for every k ≥ 3. Recognition of graphs on which every such matching is maximum is therefore coNP-complete for fixed k ≥ 3.

Two maximum matchings already give two distinct local optima [7]. The question here is whether two different sizes occur. Dean et al. [3] give a linear-time algorithm to find a 3-maximal matching. Page 7 shows why the perfect matching assumption matters at k = 2.

The hard instances satisfy two additional conditions. Every k-maximal matching has size n − 1 or n. For any fixed 0 &lt; α &lt; 1/k, we may also require that every matching of at most ⌊αn⌋ edges extends to a perfect matching. The construction actually gives a neighborhood expansion guarantee, with an asymptotically sharp coefficient.

## A short proof of the minimum-size conjecture

Write β<sub>j</sub>(G) for the smallest size of a j-maximal matching. Manlove [1, 2] conjectured NP-completeness of deciding β<sub>k</sub>(G) ≤ b in bipartite graphs for each fixed k > 2, with b supplied as input. Our theorem proves hardness already at b = n − 1. A shorter proof for the input-bound problem needs no perfect matching.

**Lemma 1.** In a bipartite graph G with left side L, attach a private path of length 2d to each v in L, starting at v = u<sub>0</sub> and continuing a<sub>1</sub>, u<sub>1</sub>, …, a<sub>d</sub>, u<sub>d</sub>. Write H<sub>d</sub> for the result. For j, d ≥ 1,

= β<sub>j+d</sub>(H<sub>d</sub>) = d|L| + β<sub>j</sub>(G).

**Projection.** Every (j + d)-maximal matching covers every private column a<sub>i</sub>. Otherwise go outward from it to u<sub>i</sub>. This row is free or matched to the next column. Continuing reaches a free row in at most d new edges. Thus restriction to G loses exactly d|L| edges. If a root v is free in the restriction, its path, including v, has one free row u<sub>i</sub>. The pairs u<sub>r−1</sub>a<sub>r</sub> for 1 ≤ r ≤ i are forced, starting at v. An augmentation costing at most j in G from v would lift by first walking back from u<sub>i</sub> to v at extra cost i ≤ d. Hence the restriction is j-maximal.

**Lifting.** Given a j-maximal matching in G, match each a<sub>i</sub> to u<sub>i−1</sub> on paths rooted at free rows and to u<sub>i</sub> elsewhere. Every free row is a tip u<sub>d</sub> and every free column is original. A simple augmenting path must spend d new edges to reach its root. It cannot enter any other private path and return to G. Its suffix costs more than j. This proves the equality.

Start from bipartite minimum maximal matching [11] with j = 1, d = k − 1 and map b to b + d|L|. This gives a polynomial reduction for each fixed k ≥ 2. In particular d = 1 reproves the bipartite hardness of Dean et al. [3, Theorem 3] and the matching step of Bonomo et al. [10, Theorem 7]. Alternating search verifies a certificate. Page 6 gives a planar proof. In the main reduction on pages 3–5, every edge lies in a perfect matching.

---

# Shortest augmentations
! The witness, the easy cases and the role of expansion

Let ℓ(M) be the minimum number of new edges on an M-augmenting path, with ℓ(M) infinite for maximum matchings. Direct each edge from row to column and allow matched edges also in reverse. A shortest directed path from a free row to a free column is augmenting. A matched forward step would force an immediate reversal. Count only forward steps.

## One exposed pair suffices

**Lemma 2.** Augmenting along a shortest path cannot decrease ℓ. Indeed, perform two successive shortest augmentations M, M′, M″ whenever possible. The symmetric difference of M and M″ contains at least two disjoint M-augmenting paths. Thus

= 2ℓ(M) ≤ |M″ ∖ M| ≤ ℓ(M) + ℓ(M′).

The case in which M′ is maximum is immediate. This is standard shortest-path monotonicity [4]. See also [10, Lemma 3] for k = 2. Starting from any nonmaximum k-maximal matching, we can therefore reach size n − 1 without losing k-maximality. The question is exactly whether R(G) > k, where R(G) is the maximum of ℓ(M) over matchings of size n − 1. A matching and an alternating breadth-first search certify membership in NP.

**Algorithms for k = 1, 2.** For fixed 1 ≤ a ≤ n, Lemma 2 gives β<sub>k</sub>(G) ≤ n − a exactly when a k-maximal matching of size n − a exists. Try every pair of a-element sets of rows X and columns Y with no edges between them. Delete X and Y. For k = 2 also delete all edges between their original neighborhoods N(Y) and N(X), precisely the possible matched middle edges of a three-edge augmentation. A perfect matching of the remaining graph gives exactly the required witness, and conversely. There are at most n<sup>2a</sup> tests, or n² for a = 1.

**What changes at three.** For a matching M exposing just x,y with xy absent, let T be the rows on columns in N(x), and U the columns occupied by rows in N(y). Then ℓ(M) > 3 exactly when T × U contains no edge. An edge ib in this rectangle gives the path x — M(i) — i — b — M<sup>−1</sup>(b) — y if b ≠ M(i). If b = M(i), use x — b — i — y. Conversely the middle edge of any augmenting path of length three or five lies in the rectangle.

## A sharp upper bound

Say G has **surplus at least r** if every nonempty row set S has at least min(n, |S| + r) neighbors, for an integer 0 ≤ r &lt; n. This implies a perfect matching by Hall’s theorem. After fixing a matching of size a ≤ r and deleting its endpoints, each remaining nonempty S has at least min(n − a, |S| + r − a) ≥ |S| neighbors. Hall therefore extends the prescribed matching. For connected balanced bipartite graphs this is the standard extendability criterion [5].

Start from the free row x. From reached rows S, an unsuccessful round gives exactly {x} ∪ M<sup>−1</sup>(N(S)). Because the free column is absent from N(S), the size grows by at least r + 1. Hence k unsuccessful rounds require n ≥ 1 + k(r + 1). In particular,

= R(G) ≤ ⌈n / (r + 1)⌉.

Equality is possible. Number rows and columns from 1 to n and join row i to every column j ≤ i + r. The largest row index in S proves the surplus bound. Match row i + 1 to column i for i &lt; n. Each failed round grows the reached prefix by exactly r + 1.

---

# A construction with extendable edges
! Reduction from Balanced Complete Bipartite Subgraph [6]

Fix k ≥ 3 and put d = k − 3. Given an h × h binary matrix A and 1 ≤ p ≤ h, seek a p × p all-ones submatrix. Isolated vertices can balance the two input sides. Choose an integer s ≥ 2 polynomially bounded in h. Append s − 1 all-ones rows and columns, including ones at their intersections. Call the padded matrix B and put

= t = h + s − 1,     q = p + s − 1,     m = 2t + s + 1.

B has a q × q all-ones submatrix exactly when A has a p × p one. In the reverse direction, at least p original rows and p original columns survive.

## Vertices and edges

Take m ordinary rows and m ordinary columns. Call the first t on each side low and the rest high. Choose q high rows P and q high columns Q. Keep all ordinary edges except the ones indexed by a 1 in the low-by-low block B. Add a column y adjacent exactly to P.

Add a row x in a singleton group X<sub>0</sub>, row groups X<sub>1</sub>, …, X<sub>d</sub> and column groups C<sub>1</sub>, …, C<sub>d</sub>, each group of positive index having size s. All ordinary rows see all C groups. Rows of X<sub>i</sub> see all C<sub>j</sub> with j ≤ i + 1. Of the X groups, only X<sub>d</sub> sees ordinary columns, exactly Q. There are no further edges. If d = 0, x simply sees Q. Each side has n = m + ds + 1 = 2h + ks vertices.

[block diagram]

**Example.** In the diagram take h = p = 1, k = 5 and s = 2. The new graph has 12 vertices per side. The padded 2 × 2 block B is all ones except possibly its original entry. Flipping that entry from zero to one deletes a single edge and raises the worst repair from five to six steps.

## Checking the surplus

The graph is connected via the high vertices and the C groups when present. We prove surplus at least s − 1. If a nonempty row set S consists only of X rows, let i be its largest group index. It has at most 1 + is rows and sees (i + 1)s columns when i &lt; d, or ds + q when i = d. Both counts suffice since q ≥ s.

If S contains ordinary rows but only low ones among them, it sees at least ds + m − t columns and has at most ds + 1 + t rows. The difference is at least s. If S contains a high row, only y can be missing. In that case S avoids P, so |S| ≤ n − q, giving surplus at least q − 1. This proves the claim, including the existence of a perfect matching.

---

# Which vertices can be exposed?
! The reverse implication for arbitrary exposed vertices

Take any nonperfect matching and start alternating search from **all** free rows. Round zero contains just those rows. One round follows all forward edges from reached rows and then reverses the matching on the columns found, unless a free column ends the search. Reached sets are cumulative. A directed walk to a free column is enough, since cycles can be removed.

## 1   All prefix columns are reached by round d

For free rows F and reached rows S, a failed round gives F ∪ M<sup>−1</sup>(N(S)). The sets are disjoint and |N(S)| &lt; n, so the gain is at least |F| + s − 1 ≥ s. Thus j failed rounds reach at least 1 + js rows. For j ≥ 1, the groups X<sub>0</sub> through X<sub>j−1</sub> together hold only 1 + (j − 1)s rows. Hence after round j there is an ordinary row or an X row of index at least j. At round zero every row sees C<sub>1</sub> if it exists. Applying the argument for j &lt; d shows that all C groups have been reached by round d. For d = 0 this assertion is empty.

If the search has not succeeded, all ds columns in these groups are matched. Their mates and all free rows have been reached. A free column must now be ordinary or y.

## 2   One reached ordinary row is enough

Suppose an ordinary row u has been reached by round d. Any ordinary target column z can be reached within two more forward steps, unless the search succeeds sooner. The row u sees at least m − t ordinary columns. If none is free, at most s of their distinct mates lie in X<sub>d</sub> (just one possible when d = 0), and at most t ordinary mates miss z. No other X group can be a mate. Since m − t > s + t, one of those mates must be adjacent to the target z.

If y is free, choose a row of P. If free or matched to a C column, that row is already reached. Otherwise reach its ordinary matched column, reverse to the row and take its edge to y. Thus the cost is at most d + 3 = k.

With at least two free rows, the ds mates of C and those free rows cannot all fit in the ds + 1 special rows. An ordinary row is reached and some ordinary column is free. The cost is then at most d + 2 = k − 1. In particular a nonperfect k-maximal matching has size exactly n − 1.

## 3   The only remaining case determines a biclique

If no ordinary row has been reached by round d, the mates of all C columns and the one free row exhaust the X groups. No X row is matched outside. Exactly one column among the ordinary columns and y is free. Replace all X groups and C columns by a single free row with neighbors Q, retaining all ordinary matching edges and any edge to y.

Every augmentation in this reduced graph lifts at extra cost at most d. Indeed, all of X<sub>d</sub> have been reached by round d and see Q. Prepend such a walk to the first edge into Q and erase any cycles. If an ordinary column is free, a step into Q either succeeds or reaches an ordinary row via its mate. The two-step argument above then finishes within k steps altogether. This also covers k = 3, when there are no C columns and the reduced graph equals the original one.

If only y is free on the column side, one step into Q, at most two to the matched column of a row in P, and one to y suffice in the reduced graph. Hence R(G) ≤ d + 4.

---

# The biclique and the size gap
! Completion of the reduction and the effect of varying the size threshold

If the original cost exceeds k, y is free and the reduced cost exceeds three. The rectangle test on page 2 gives q rows T matched to Q and q columns U occupied by P, with no edge in T × U. The only missing ordinary edges are at ones of B. This yields the required biclique.

**Which rows can be free?** In fact only x can be free when the cost exceeds k. Let i be the highest X index reached by round j. If i &lt; d, the first (i + 1)s columns of C have distinct mates in X. These mates and the free row force index at least i + 1 by the next round. Reaching X<sub>d</sub> before round d would give a repair of cost at most (d − 1) + 4 = k. Hence the highest index at round j is exactly j for 0 ≤ j ≤ d. The free row is x. For each j, the mates of the first js columns in C fill X<sub>1</sub> through X<sub>j</sub>, so C<sub>j</sub> is matched to X<sub>j</sub> for 1 ≤ j ≤ d.

## Constructing a witness

Choose q low rows T and q low columns U. For a YES input, take the p rows and p columns of a biclique in A together with all s − 1 added rows and columns. For a NO input, any such sets of size q suffice. Match T to Q and P to U by arbitrary bijections. Each side has m − t − q ≥ t − q high vertices left. Match remaining low vertices to distinct high vertices across the graph, then pair the remaining high rows and columns. Match each X<sub>i</sub> to C<sub>i</sub> for 1 ≤ i ≤ d. Only x and y are free.

Under this matching, the rows reached by round j are exactly X<sub>0</sub> through X<sub>j</sub> for 0 ≤ j ≤ d. Indeed, before reaching X<sub>d</sub> the only forward steps go to C columns, whose mates are in the corresponding X groups. Thus **every directed walk from x to X<sub>d</sub> in the full graph uses at least d forward steps**. Only X<sub>d</sub> can exit to an ordinary column, so an earlier detour is impossible. The last exit from X on any augmenting path starts a repair in the reduced graph. Conversely a reduced repair lifts through the d successive layers. The cost is exactly d plus the reduced cost.

The reduced cost is at least three because the row seeing Q is not adjacent to y and P is matched to low columns. It exceeds three exactly when T × U is all ones in B.

> **Without a biclique** we have R(G) = k and β<sub>k</sub>(G) = n.<br/>**With a biclique** we have R(G) = k + 1 and β<sub>k</sub>(G) = n − 1.

For fixed 0 &lt; α &lt; 1/k choose s = ch for an integer constant c ≥ 2 with c(1 − αk) ≥ 2α + 1. Then s − 1 ≥ αn and the reduction has linear vertex growth. Conversely, surplus r ≥ ⌊n/k⌋ forces R(G) ≤ k by page 2. This locates the limiting coefficient. It makes no hardness assertion for every possible additive distance from the boundary.

## When the allowed deficiency varies

For each fixed k ≥ 1, deciding β<sub>k</sub>(G) ≤ n − a with a supplied is NP-complete on bipartite graphs with a perfect matching, and W[1]-hard parameterized by a. For k = 1 this is the matching gap problem [13]. Here a is the requested gap.

Take the h × h input A from page 3. On 2h rows and 2h columns keep every edge except those indexed by a 1 in A in the first h rows and columns. Denote this graph by F. It has a perfect matching by pairing the first half on each side with the other half opposite. A maximal matching leaving a ≥ 1 free vertices per side must expose only first-half vertices, since all others are universal across the bipartition. The free sets index an all-ones square. Conversely, expose any such square, match all remaining first-half vertices to second-half vertices and pair the leftovers. Thus 2h − β<sub>1</sub>(F) is the largest all-ones square order, or zero if none exists.

Apply Lemma 1 with j = 1 and d = k − 1, taking H<sub>0</sub> = F. Both the side size and the minimum increase by 2hd, and a perfect matching extends along the paths. Set a = p. The gap is unchanged, so this preserves the biclique parameter exactly [6, 12].

---

# A planar proof for the input bound
! A second starting point for Lemma 1, using graphs of maximum degree three

> **Corollary.** For every fixed k ≥ 1, deciding β<sub>k</sub>(G) ≤ b with b given as input is NP-complete even for planar bipartite graphs of maximum degree three.

We give a reduction from the planar cubic case of the perfect code problem [8]. A perfect code in a graph F is a vertex set whose closed neighborhoods partition the vertices of F. Write ρ(F) for the maximum size of a set with pairwise disjoint closed neighborhoods. The incidence construction below is related to classical subdivision reductions for edge domination [9].

## An exact identity for subdivision graphs

For a simple graph F with v vertices and e edges, form the bipartite graph I(F) with one row per edge and one column per vertex. Join each edge to its two endpoints. This just subdivides each edge once. We claim

= β<sub>1</sub>(I(F)) = v − ρ(F).

Take a maximal matching. If two free columns are adjacent in F, their common edge-row can be added to the matching with either endpoint. If they have a common neighbor in F, the two rows for the edges to that neighbor must both be matched to it, which is impossible. Thus the free columns have disjoint closed neighborhoods in F. There are at most ρ(F) such columns.

Conversely, take a set S attaining ρ(F). Match every edge-row incident with S to its other endpoint. Those endpoints lie outside S and are distinct by simplicity and disjointness. Extend this matching greedily to a maximal one. No column in S can be covered, since every incident row is already matched. This proves the identity.

## Preserving planarity and degree

Now take F planar and cubic. Each closed neighborhood has size four, so F admits a perfect code exactly when ρ(F) ≥ ⌈v / 4⌉. If 4 does not divide v the inequality is impossible. Attach the paths of Lemma 1 to the e rows of I(F), taking d = k − 1. For k = 1 attach nothing. Thus

= β<sub>k</sub>(H<sub>d</sub>) = de + v − ρ(F),      b = de + ⌊3v / 4⌋.

The inequality β<sub>k</sub>(H<sub>d</sub>) ≤ b is equivalent to the perfect code condition. Each original row had degree two, so these attachments preserve the degree bound. They also preserve planarity and bipartiteness. The construction has linear size for fixed k. It also has no four-cycle. Such a cycle in I(F) would require two edges of F with the same endpoints, and no attached path creates a cycle. The certificate check on page 1 proves membership in NP.

**Scope.** For nonempty cubic F the left side exceeds the right by e − v = v / 2. This proves the input-bound conjecture independently of Dean et al. It shares Lemma 1 with the first proof. The balanced construction on pages 3–5 uses neither approach.

## Earlier proofs for k = 2

Dean et al. [3] reduce from Exact Cover by 3-Sets. In their proof of Theorem 7, Bonomo et al. [10] replace each original edge by a graph with eight new vertices and nine edges. For bipartite input, Lemma 1 with j = d = 1 retains all original edges and adds two vertices and two edges per left vertex. A pendant path creates no cycle but retains every original one. Starting with I(F) ensures the absence of four-cycles.

---

# When do the two color numbers agree?
! Co-bipartite graphs with and without a perfect matching in the complement

Let H be the complement of a bipartite graph G = (L, R, E). Write N = |L| + |R|, ν for the maximum matching size in G and δ = N − 2ν. A b-coloring is a proper coloring in which each color has a vertex adjacent to a vertex of every other color. Write χ<sub>b</sub> for the largest number of colors in such a coloring.

Each side is a clique in H. The two-vertex color classes form a matching in G, and every matching gives a coloring by leaving the remaining vertices in singleton classes. Hence χ(H) = N − ν. By Bonomo et al. [10, Lemma 2], the b-colorings correspond exactly to 2-maximal matchings. Thus

= χ<sub>b</sub>(H) − χ(H) = ν − β<sub>2</sub>(G).

> **Theorem.** Deciding χ<sub>b</sub>(H) = χ(H) is polynomial if G has a perfect matching and coNP-complete on arbitrary co-bipartite graphs H. Hardness holds even when the gap is promised to be zero or one.

Sampaio [15] proved coNP-completeness for general graphs. At c = 1 the gap is already at most one. His graph is the disjoint union of a bipartite graph and a clique. It can contain an independent triple, whereas the vertices of H partition into two cliques.

## The algorithm and its scope

For 1 ≤ a ≤ ν, a gap of at least a is equivalent by Lemma 2 to a 2-maximal matching of size ν − a. In the page 2 test take |X| = |L| − ν + a and |Y| = |R| − ν + a. This gives at most N<sup>δ+2a</sup> perfect matching tests, hence an XP algorithm in a + δ. If G has a perfect matching and n vertices per side, the bound is n<sup>2a</sup>. Negating the test at a = 1 decides equality. Gaps above ν are impossible.

For variable a, testing χ<sub>b</sub>(H) ≥ χ(H) + a is NP-complete and W[1]-hard in a already when δ = 0 by page 5. Both hardness results carry over to all co-bipartite graphs.

## Hardness for one extra color

Take the h × h binary matrix A and target 1 ≤ p ≤ h from page 3 [6]. Give G a row x, h data rows and h universal rows. Use three column groups Q, B and D of sizes p, h and h. Row x sees exactly Q. Data rows see all of Q and D, and see column j of B from row i exactly when A<sub>ij</sub> = 0. Universal rows see every column. Match x into Q, data rows to D and universal rows to B. Thus ν = 2h + 1 and δ = p − 1. Construction takes O(h²) time.

Consider any nonmaximum 2-maximal matching. Some column is free, so every universal row is matched. If a data row were free, all h columns of D would have to be matched. At most h − 1 could be matched to data rows, and x misses D. A column of D matched to a universal row would then give a three-edge augmentation to a free column.

Thus x is the only free row and exactly p columns are free. Each column of Q is adjacent to x, so it must be matched. A universal mate would give a three-edge augmentation from x to any free column. Hence Q has p distinct data mates. Those p data rows must miss every free column. Hence the free columns lie in B and together with the mates of Q specify a p × p all-ones square.

Conversely, given such a square, match its p rows to Q and the other data rows into D. Match the h universal rows to the remaining p columns of D and h − p unselected columns of B. Only x and the selected columns of B are free. Row x misses B. Every three-edge augmentation would have to go from x through Q and a selected row to a selected column. All such last edges are absent. Thus the gap is one on YES inputs and zero otherwise. A deficient 2-maximal matching is a polynomial certificate of strict inequality.

---

# Consequences and references
! Two further restrictions on the coloring problem

**Parameter dependence.** In the reduction on page 7 the requested gap a is one and a + δ = p. Thus the gap test is W[1]-hard even in the combined parameter a + δ by [12]. The XP algorithm has an exponent that depends on this parameter. Taking p ≥ 2 already gives hardness without a perfect matching, since instances with p = 1 are trivial. Adding p − 1 isolated rows balances the parts without changing ν or β<sub>2</sub>.

**Planar complements.** For an arbitrary bipartite G, the identity on page 7 gives χ<sub>b</sub>(H) = N − β<sub>2</sub>(G). Page 6 with k = 2 therefore gives NP-completeness for a supplied color target N − b even when G is planar, subcubic and four-cycle-free. Its complement H is 2P<sub>2</sub>-free, as in [14, Lemma 8]. This reduction concerns the supplied target. The one-extra-color proof uses a different construction.

## References

[1] [D. F. Manlove. On the 2-maximal independence number of a graph.](https://www.dcs.gla.ac.uk/~davidm/pubs/6525.pdf#page=8) Glasgow technical report TR-1997-33, §5, p. 8. Revised copy. See also [2].

[2] [D. F. Manlove. Minimaximal and maximinimal optimisation problems.](https://theses.gla.ac.uk/536/1/1998manlovephd.pdf#page=103) PhD thesis, University of Glasgow, 1998, §5.3.6, printed p. 92, final paragraph.

[3] [B. C. Dean, S. M. Hedetniemi, S. T. Hedetniemi, J. Lewis and A. A. McRae. Matchability and k-maximal matchings.](https://doi.org/10.1016/j.dam.2010.09.006) Discrete Applied Mathematics 159 (2011), 15–22.

[4] [J. E. Hopcroft and R. M. Karp. An n<sup>5/2</sup> algorithm for maximum matchings in bipartite graphs.](https://doi.org/10.1137/0202019) SIAM Journal on Computing 2 (1973), 225–231.

[5] [N. Robertson, P. D. Seymour and R. Thomas. Permanents, Pfaffian orientations, and even directed circuits.](https://web.math.princeton.edu/~pds/papers/even/paper.pdf) Annals of Mathematics 150 (1999), 929–975, (3.1).

[6] M. R. Garey and D. S. Johnson. Computers and Intractability (1979), problem GT24. See also [R. Peeters (2003), introduction](https://doi.org/10.1016/S0166-218X(03)00333-0) for the balanced decision problem.

[7] [Y. Kobayashi, K. Kurita and Y. Yamaguchi. Finding One Local Optimum Is Easy—but What About Two?](https://arxiv.org/pdf/2507.07524#page=9) Theorem 5, polynomial time for two distinct k-maximal matchings at fixed k.

[8] [J. Kratochvíl. Regular codes in regular graphs are difficult.](https://www.sciencedirect.com/science/article/pii/0012365X94900264) Discrete Mathematics 133 (1994), 191–205. See also [J. A. Telle, Theorem 5](https://www.cs.helsinki.fi/njc/njc1_papers/number1/reg_paper3.pdf#page=11).

[9] [J. D. Horton and K. Kilakos. Minimum edge dominating sets.](https://doi.org/10.1137/0406030) SIAM Journal on Discrete Mathematics 6 (1993), 375–387.

[10] [F. Bonomo, O. Schaudt, M. Stein and M. Valencia-Pabon. b-Coloring is NP-hard on co-bipartite graphs and polytime solvable on tree-cographs.](https://www.dim.uchile.cl/~mstein/b-colo.pdf#page=4) Algorithmica 73 (2015), 289–305. Lemmas 2–3 and Theorem 7.

[11] [M. Yannakakis and F. Gavril. Edge dominating sets in graphs.](https://doi.org/10.1137/0138030) SIAM Journal on Applied Mathematics 38 (1980), 364–372.

[12] [B. Lin. The parameterized complexity of k-Biclique.](https://arxiv.org/abs/1406.3700) W[1]-hardness of balanced biclique with the target order as parameter.

[13] [Z. Deniz, T. Ekim, T. R. Hartinger, M. Milanič and M. Shalom. On two extensions of equimatchable graphs.](https://arxiv.org/abs/1612.08531) Theorems 2.9–2.10 on the ordinary matching gap.

[14] [J. Ahn, T. Eagling-Vose, F. Lucke, D. Manlove, F. Mendoza Granada and D. Paulusma. Optimal b-Colourings and Fall Colourings in H-Free Graphs.](https://arxiv.org/pdf/2603.26214#page=7) Full version, Lemma 8. [WG 2026, article 2](https://doi.org/10.4230/LIPIcs.WG.2026.2).

[15] [L. Sampaio Rocha. Algorithmic aspects of graph colouring heuristics.](https://theses.hal.science/tel-00759408/file/AlgorithmicAspectsGraphColouring.pdf#page=77) PhD thesis, Université de Nice Sophia Antipolis, 2012, §6.1, printed p. 72, case c = 1.
