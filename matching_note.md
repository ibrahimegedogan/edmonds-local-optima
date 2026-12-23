# When is every k-maximal matching maximum?

Given a finite bipartite graph with a perfect matching, can a smaller matching resist every augmentation that uses at most $k$ new edges? For fixed positive $k$, it suffices to look for a matching that leaves one vertex free on each side. At $k=1,2$ we can test each exposed pair by deleting edges and finding a perfect matching. At $k=3$ the test can encode a biclique, and each extra layer in the construction raises the cost by one.

An augmenting path alternates between edges outside and inside a matching $M$ and joins two free vertices. A path with $j$ new edges has $2j-1$ edges in all. Flipping it removes $j-1$ matched edges and inserts $j$ others. A matching is **$k$-maximal** if it admits no such path with $1\le j\le k$. Equivalently, no replacement with these counts improves $M$, since the symmetric difference with a larger matching contains an augmenting path.

On the path $1,2,3,4$, the middle edge alone is $1$-maximal. The only augmentation replaces it by both end edges, so it costs two. The matching is therefore neither $2$-maximal nor maximum.

**Theorem (complexity threshold).** Fix an integer $k\ge1$. Given a bipartite graph with $n\ge1$ vertices on each side and a perfect matching, decide whether some matching of size below $n$ has no augmenting path with at most $k$ new edges. This problem is polynomial-time solvable for $k=1,2$ and NP-complete for every fixed $k\ge3$. On the same inputs, recognizing graphs in which every $k$-maximal matching is maximum is coNP-complete for each fixed $k\ge3$.

Two distinct maximum matchings already give two distinct local optima [7]. Here we ask whether two *sizes* occur. Dean et al. [3] find a $3$-maximal matching in linear time. The [coloring problem](#when-do-the-two-color-numbers-agree) will show why the perfect matching hypothesis matters at $k=2$.

**Proof plan.** First we separate the problem with a supplied size bound from the theorem. For the theorem, [shortest augmentations](#shortest-augmentations) reduce the search to one free pair and give the algorithms for $k=1,2$. The [construction](#a-construction-with-extendable-edges) hides the input matrix among missing edges. We [locate the free vertices](#which-vertices-can-be-exposed) of any witness, then [recover a biclique and prove the converse](#the-biclique-and-the-size-gap).

On the hard instances every $k$-maximal matching has size $n-1$ or $n$. For any fixed $0<\alpha<1/k$ we can also require that every matching of at most $\lfloor\alpha n\rfloor$ edges extend to a perfect matching. A neighborhood bound gives this guarantee and explains why the coefficient is asymptotically sharp.

The [Lean statement map](lean/README.md#statement-map) follows the eight parts in order, counting this opening as part 1. It covers the finite combinatorics and reduction equivalences. The [formal private-path identity](lean/PrivatePath.lean#L242) takes natural indices, including zero. Lemma 1 below uses positive indices. Complexity, source-problem hardness and the planarity argument are external.

### A short proof of the minimum-size conjecture

Write $\beta_j(G)$ for the smallest size of a $j$-maximal matching. Manlove [1, 2] conjectured that deciding $\beta_k(G)\le b$ in bipartite graphs is NP-complete for each fixed $k>2$ when $b$ is part of the input. The theorem gives hardness already at $b=n-1$. For a supplied bound we can increase the augmentation cost by a prescribed amount without assuming a perfect matching.

**Lemma 1 (private paths).** Let $G$ be a finite bipartite graph with left side $L$, and let $j,d\ge1$ be integers. At each $v\in L$ attach a private path of length $2d$ starting at $v=u_0$ and continuing through the pairs $a_i,u_i$ in order for $1\le i\le d$. Call the resulting graph $H_d$. If $\beta_i$ denotes the minimum size of a matching with no augmentation using at most $i$ new edges, then

$$
\beta_{j+d}(H_d)=d\lvert L\rvert+\beta_j(G).
$$

**Proof.** We project a matching to $G$ for the lower bound and lift one to $H_d$ for the upper bound. Call left vertices rows and right vertices columns.

**Project the matching.** Every $(j+d)$-maximal matching covers each private column $a_i$. From a free $a_i$ we could go outward to $u_i$. This row is free or matched to the next column. Continuing outward would reach a free row in at most $d$ new edges. Restriction to $G$ thus loses exactly $d\lvert L\rvert$ edges.

If a root $v$ is free in the restriction, its path, including $v$, has one free row $u_i$. Starting at $v$ forces the pairs $u_{r-1}a_r$ for $1\le r\le i$. An augmentation from $v$ costing at most $j$ in $G$ would lift by walking back from $u_i$ to $v$ at extra cost $i\le d$. Hence the restriction is $j$-maximal.

**Lift the matching.** Given a $j$-maximal matching in $G$, match each $a_i$ to $u_{i-1}$ on paths rooted at free rows and to $u_i$ elsewhere. Every free row is now a tip $u_d$, and every free column is original. A simple augmenting path spends $d$ new edges to reach its root. It cannot enter another private path and return to $G$, so its suffix costs more than $j$. This lift adds exactly $d\lvert L\rvert$ edges and proves equality.

**Apply the identity.** Start from bipartite minimum maximal matching [11]. Set $j=1$ and $d=k-1$, and replace $b$ by $b+d\lvert L\rvert$. This is a polynomial reduction for each fixed $k\ge2$. In particular $d=1$ reproves the bipartite hardness of Dean et al. [3, Theorem 3] and the matching step of Bonomo et al. [10, Theorem 7]. Alternating search verifies a certificate. The [planar proof](#a-planar-proof-for-the-input-bound) uses a different starting problem. In the [balanced reduction](#a-construction-with-extendable-edges) every edge lies in a perfect matching.

## Shortest augmentations

Let $\ell(M)$ be the minimum number of new edges on an $M$-augmenting path, with value $+\infty$ for a maximum matching. Thus $M$ is $k$-maximal exactly when $\ell(M)>k$.

Direct each edge from row to column and allow matched edges also in reverse. Count only forward steps. A shortest directed path from a free row to a free column is augmenting, since a matched forward step would force an immediate reversal. On the four-vertex path, the two forward steps give $\ell(M)=2$ for the middle edge.

### One exposed pair suffices

To search only matchings one edge short of maximum, we need to preserve the lower bound on augmentation cost as the matching grows.

**Lemma 2 (shortest augmentation).** Let $M$ be a nonmaximum matching in a finite bipartite graph. Let $M'$ result from flipping a shortest augmenting path for $M$. Write $\ell$ for the minimum number of new edges on an augmenting path, with value $+\infty$ at a maximum matching. Then $\ell(M')\ge\ell(M)$.

**Proof.** If $M'$ is maximum, the infinity convention gives the claim. Otherwise flip a shortest augmenting path for $M'$ to obtain $M''$.

The size has increased by two. The symmetric difference of $M$ and $M''$ therefore contains at least two disjoint paths augmenting $M$. Each uses at least $\ell(M)$ edges outside $M$. Together the flips add at most $\ell(M)+\ell(M')$ edges, so

$$
2\ell(M)\le\lvert M''\setminus M\rvert\le\ell(M)+\ell(M').
$$

Subtracting $\ell(M)$ proves the claim. This is the shortest-path monotonicity of Hopcroft and Karp [4]. See also [10, Lemma 3] for $k=2$.

**Reduce to one pair.** Suppose the graph has $n\ge1$ vertices on each side and a perfect matching. Starting from any nonmaximum $k$-maximal matching, iterate Lemma 2 to reach size $n-1$. Thus the theorem asks whether $R(G)>k$, where

$$
R(G)=\max_{\lvert M\rvert=n-1}\ell(M).
$$

An alternating breadth-first search verifies the proposed matching in polynomial time, proving membership in NP.

### Algorithms for one or two new edges

**Test the exposed sets.** For fixed $1\le a\le n$, Lemma 2 gives $\beta_k(G)\le n-a$ exactly when a $k$-maximal matching of size $n-a$ exists. Try all sets $X$ of $a$ rows and $Y$ of $a$ columns with no edges between them. Delete $X$ and $Y$. For $k=2$ also delete every edge between their original neighborhoods $N(Y)$ and $N(X)$. Test the remaining graph for a perfect matching.

**Correctness.** The nonadjacency of the free sets excludes one-edge augmentations. The extra deletions exclude precisely the possible matched middle edges of three-edge augmentations. Thus any perfect matching found gives the required witness, and every witness survives the test for its own free sets. On the four-vertex path the extra deletion removes the middle edge when the two ends are free.

**Cost.** There are at most $n^{2a}$ tests, or $n^2$ for $a=1$. This proves the polynomial part of the theorem.

### What changes at three

Suppose a matching $M$ exposes exactly one row $x$ and one column $y$, with $xy$ absent. Let $T$ be the rows matched to columns in $N(x)$ and $U$ the columns occupied by rows in $N(y)$. Then $\ell(M)>3$ exactly when $T\times U$ contains no edge.

Indeed, an edge $ib$ in the rectangle with $b\ne M(i)$ gives the path

$$
x,\ M(i),\ i,\ b,\ M^{-1}(b),\ y.
$$

If $b=M(i)$, use $x,b,i,y$. Conversely, the middle edge of any three- or five-edge augmentation lies in the rectangle. This is the [rectangle test](lean/ShortestAug.lean#L194) used below.

### A sharp upper bound

A balanced bipartite graph has **surplus at least $r$** if every nonempty row set $S$ has at least $\min(n,\lvert S\rvert+r)$ neighbors, where $0\le r<n$ is an integer. Hall's theorem gives a perfect matching. After fixing a matching of size $a\le r$ and deleting its endpoints, each remaining nonempty $S$ has at least $\min(n-a,\lvert S\rvert+r-a)\ge\lvert S\rvert$ neighbors. Hall therefore extends the prescribed matching. For connected balanced bipartite graphs this is the standard extendability criterion [5].

**Bound the search.** Start from the free row $x$ of a matching of size $n-1$. From reached rows $S$, an unsuccessful round gives exactly $\{x\}\cup M^{-1}(N(S))$. The free column is missing from $N(S)$, so the reached set grows by at least $r+1$. Thus $k$ unsuccessful rounds require $n\ge1+k(r+1)$, which gives

$$
R(G)\le\left\lceil\frac{n}{r+1}\right\rceil.
$$

**Attain the bound.** Number both sides from $1$ to $n$ and join row $i$ to every column $j\le i+r$. The largest index in $S$ proves the surplus bound. Match row $i+1$ to column $i$ for $i<n$. Each failed round grows the reached prefix by exactly $r+1$, and the first round reaching column $n$ attains the ceiling.

## A construction with extendable edges

We reduce from Balanced Complete Bipartite Subgraph [6]. Fix $k\ge3$ and put $d=k-3$. Given an $h\times h$ binary matrix $A$ and $1\le p\le h$, seek a $p\times p$ all-ones submatrix. Isolated vertices can balance the two input sides.

Choose an integer $s\ge2$ polynomially bounded in $h$. Append $s-1$ all-ones rows and columns, including ones at their intersections. Call the padded matrix $B$ and set

$$
\begin{aligned}
t &= h+s-1,\\
q &= p+s-1,\\
m &= 2t+s+1.
\end{aligned}
$$

Adding the new indices extends any solution in $A$ to a $q\times q$ all-ones square in $B$. Conversely, any such square in $B$ retains at least $p$ original rows and $p$ original columns.

### Vertices and edges

Take $m$ ordinary rows and $m$ ordinary columns. Call the first $t$ on each side low and the rest high. Choose $q$ high rows $P$ and $q$ high columns $Q$. Keep all ordinary edges except those indexed by a one in the low-by-low block $B$. Add a column $y$ adjacent exactly to $P$.

Add a row $x$ in a singleton group $X_0$, row groups $X_1,\ldots,X_d$ and column groups $C_1,\ldots,C_d$. Each group of positive index has size $s$. The table gives all adjacencies for $0\le i\le d$ and $1\le j\le d$. Each side has $n=m+ds+1=2h+ks$ vertices.

| Rows | Ordinary columns | $C_j$ | $y$ |
| --- | --- | --- | --- |
| Low | All except ones of $B$ | All | None |
| High | All | All | $P$ only |
| $X_i$, $i<d$ | None | $j\le i+1$ | None |
| $X_d$ | Exactly $Q$ | All | None |

When $d=0$, the row $x$ sees exactly $Q$.

**Example.** Take $h=p=1$, $k=5$ and $s=2$. The graph has 12 vertices per side. The padded $2\times2$ block $B$ is all ones except possibly its original entry. Changing that entry from zero to one deletes a single edge. We will see why this raises $R(G)$ from five to six.

### Checking the surplus

The high vertices and the $C$ groups when present connect the graph. To prove surplus at least $s-1$, classify a nonempty row set $S$ by its ordinary rows.

**No ordinary row.** Let $i$ be the largest group index in $S$. The set has at most $1+is$ rows and sees $(i+1)s$ columns if $i<d$, or $ds+q$ if $i=d$. Both counts suffice since $q\ge s$.

**Low rows but no high rows.** The set sees at least $ds+m-t$ columns and has at most $ds+1+t$ rows. The difference is at least $s$.

**A high row.** Only $y$ can be missing. In that case $S$ avoids $P$, so $\lvert S\rvert\le n-q$, giving surplus at least $q-1$. This completes the surplus proof. In particular the graph has a perfect matching and every edge extends to one.

## Which vertices can be exposed?

To extract a biclique we must handle every nonperfect matching, since the decision problem prescribes no free vertices. Start alternating search from **all** free rows. Round zero contains just these rows. A round follows all forward edges from reached rows and reverses the matching on the columns found unless a free column ends the search. Reached sets are cumulative. A directed walk to a free column suffices because cycles can be removed.

### 1   All prefix columns are reached by round d

**Count reached rows.** For free rows $F$ and reached rows $S$, a failed round gives $F\cup M^{-1}(N(S))$. The sets are disjoint and $\lvert N(S)\rvert<n$. Surplus gives a gain of at least $\lvert F\rvert+s-1\ge s$. Thus $j$ failed rounds reach at least $1+js$ rows.

**Reach the next group.** For $1\le j<d$, the groups $X_0$ through $X_{j-1}$ hold only $1+(j-1)s$ rows. After round $j$ there is therefore an ordinary row or an $X$ row of index at least $j$. Such a row sees $C_{j+1}$. At round zero every row sees $C_1$ if it exists. Thus all $C$ groups are reached by round $d$ unless the search succeeds earlier. For $d=0$ there are no such groups.

If the search has not succeeded, all $ds$ columns in these groups are matched. Their mates and all free rows have been reached. A free column must now be ordinary or $y$.

### 2   One reached ordinary row is enough

Suppose an ordinary row $u$ has been reached by round $d$. We first show that any ordinary target column $z$ is reachable within two more forward steps unless the search succeeds sooner.

The row $u$ sees at least $m-t$ ordinary columns. If none is free, at most $s$ of their distinct mates lie in $X_d$ (only one is possible when $d=0$). No other $X$ group can be a mate. At most $t$ ordinary mates miss $z$. Since $m-t>s+t$, one of the mates sees $z$.

If $y$ is free, choose a row of $P$. If free or matched to a $C$ column, that row is already reached. Otherwise reach its ordinary matched column, reverse to the row and take its edge to $y$. The cost is at most $d+3=k$.

With at least two free rows, the $ds$ mates of the $C$ columns and the free rows cannot all fit in the $ds+1$ special rows. An ordinary row is reached and some ordinary column is free. The cost is then at most $d+2=k-1$. Hence every nonperfect $k$-maximal matching has size exactly $n-1$.

### 3   The only remaining case determines a biclique

**Reduce the layers.** If no ordinary row has been reached by round $d$, the mates of all $C$ columns and the one free row exhaust the $X$ groups. No $X$ row is matched outside. Exactly one column among the ordinary columns and $y$ is free. Replace all $X$ groups and $C$ columns by a single free row with neighbors $Q$. Retain all ordinary matching edges and any edge to $y$.

**Lift a path.** Every augmentation in the reduced graph lifts at extra cost at most $d$. All rows of $X_d$ have been reached by round $d$ and see $Q$. Prepend a walk to such a row to the first edge into $Q$ and erase cycles.

If an ordinary column is free, a step into $Q$ either succeeds or reaches an ordinary row via its mate. The two-step argument then finishes within $k$ steps altogether. This includes $k=3$, when the reduced graph is the original graph.

If only $y$ is free on the column side, take one step into $Q$, at most two to the matched column of a row in $P$, and one to $y$. Thus $R(G)\le d+4$.

## The biclique and the size gap

**Extract the square.** If the original cost of a nonperfect matching exceeds $k$, the column $y$ is free and the reduced cost exceeds three. The [rectangle test](#what-changes-at-three) gives $q$ rows $T$ matched to $Q$ and $q$ columns $U$ occupied by $P$, with no edge in $T\times U$. The only missing ordinary edges are at ones of $B$, so the square yields the required biclique in $A$.

**Force the free row.** In fact only $x$ can be free in this case. Let $i$ be the highest $X$ index reached by round $j$. If $i<d$, the first $(i+1)s$ columns of the $C$ groups have distinct mates in $X$. These mates and the free row force index at least $i+1$ by the next round.

Reaching $X_d$ before round $d$ would give an augmentation of cost at most $(d-1)+4=k$. Hence the highest index at round $j$ is exactly $j$ for $0\le j\le d$. The free row is $x$. For each $j$, the mates of the first $js$ columns fill $X_1$ through $X_j$, so $C_j$ is matched to $X_j$ for $1\le j\le d$.

### Constructing a witness

**Choose the matching.** Choose $q$ low rows $T$ and $q$ low columns $U$. For a YES input use the $p$ rows and $p$ columns of a biclique in $A$ together with all $s-1$ added rows and columns. For a NO input any such sets of size $q$ suffice.

Match $T$ to $Q$ and $P$ to $U$ by arbitrary bijections. Each side has $m-t-q\ge t-q$ high vertices left. Match the remaining low vertices to distinct high vertices across the graph, then pair the remaining high rows and columns. Match each $X_i$ to $C_i$ for $1\le i\le d$. Only $x$ and $y$ are free.

**Count the steps.** By round $j$ the reached rows are exactly $X_0$ through $X_j$ for $0\le j\le d$. Before reaching $X_d$ the only forward steps go to $C$ columns, whose mates are in the corresponding $X$ groups. Every directed walk from $x$ to $X_d$ in the full graph therefore uses at least $d$ forward steps. Only $X_d$ can exit to an ordinary column, so no earlier detour is possible.

The last exit from $X$ on any augmenting path starts an augmentation in the reduced graph. Conversely, a reduced augmentation lifts through the $d$ successive layers. The original cost is exactly $d$ plus the reduced cost.

**Read the gap.** The reduced cost is at least three because the row seeing $Q$ misses $y$ and $P$ is matched to low columns. It exceeds three exactly when $T\times U$ is all ones in $B$. Combining the construction with the upper bound and the extraction gives both values.

| Input | $R(G)$ | $\beta_k(G)$ |
| --- | ---: | ---: |
| Without a biclique | $k$ | $n$ |
| With a biclique | $k+1$ | $n-1$ |

In the example with 12 vertices per side the two layers add two steps to a reduced cost of three or four. This gives the claimed change from five to six. For fixed $k$ the reduction is polynomial. Together with the certificate test this proves NP-completeness, and taking the complement gives the recognition claim.

**Scale the surplus.** For fixed $0<\alpha<1/k$ take $s=ch$ for an integer constant $c\ge2$ with $c(1-\alpha k)\ge2\alpha+1$. Then $s-1\ge\alpha n$ and vertex growth is linear. Conversely, surplus $r\ge\lfloor n/k\rfloor$ forces $R(G)\le k$ by the [upper bound](#a-sharp-upper-bound). This locates the limiting coefficient. Hardness at every additive distance from the boundary remains outside this claim.

### When the allowed deficiency varies

**Proposition (supplied gap).** Fix an integer $k\ge1$. Given a bipartite graph $G$ with a perfect matching and $n$ vertices per side, and a requested gap $1\le a\le n$, decide whether some matching of size at most $n-a$ has no augmenting path with at most $k$ new edges. This problem is NP-complete and W[1]-hard parameterized by $a$. For $k=1$ this is the matching gap problem [13].

**Proof.** On $2h$ rows and $2h$ columns keep every edge except those indexed by a one in the $h\times h$ input matrix $A$ in the first block. Call this graph $F$. Pairing each first half with the opposite second half gives a perfect matching.

A maximal matching leaving $a\ge1$ free vertices per side exposes only first-half vertices because all others are universal across the bipartition. The free sets index an all-ones square. Conversely, expose such a square, match the remaining first-half vertices to second-half vertices and pair the leftovers. Thus $2h-\beta_1(F)$ is the largest all-ones square order, or zero if none exists.

Apply Lemma 1 with $j=1$ and $d=k-1$, taking $H_0=F$ for $k=1$. Both the side size and the minimum increase by $2hd$, and a perfect matching extends along the paths. Setting $a=p$ therefore preserves the biclique parameter exactly [6, 12]. Alternating search gives membership in NP.

## A planar proof for the input bound

**Corollary.** For every fixed integer $k\ge1$, given a planar bipartite graph $G$ of maximum degree three and a size bound $b$, deciding whether some matching of size at most $b$ has no augmentation costing at most $k$ new edges is NP-complete.

**Proof plan.** We reduce from the planar cubic case of the perfect code problem [8]. A perfect code in a graph $F$ is a set whose closed neighborhoods partition the vertices of $F$. Write $\rho(F)$ for the maximum size of a set with pairwise disjoint closed neighborhoods. We first encode this packing number by a maximal matching, then apply Lemma 1. The incidence construction is related to classical subdivision reductions for edge domination [9].

### An exact identity for subdivision graphs

For a simple graph $F$ with $v$ vertices and $e$ edges, form the bipartite graph $I(F)$ with one row per edge and one column per vertex. Join each edge to its two endpoints. This subdivides each edge once. We claim that

$$
\beta_1(I(F))=v-\rho(F).
$$

**Bound the free columns.** Take a maximal matching. If two free columns were adjacent in $F$, their common edge-row would be free and could be matched to either endpoint. If they had a common neighbor in $F$, both rows for the edges to that neighbor would have to be matched to it. Thus the free columns have disjoint closed neighborhoods in $F$. There are at most $\rho(F)$ of them.

**Realize a packing.** Take a set $S$ attaining $\rho(F)$. Match every edge-row incident with $S$ to its other endpoint. These endpoints lie outside $S$ and are distinct by simplicity and disjointness. Extend greedily to a maximal matching. No column in $S$ can be covered since every incident row is already matched. This attains the bound.

### Preserving planarity and degree

Now take $F$ planar and cubic. Each closed neighborhood has size four, so $F$ admits a perfect code exactly when $\rho(F)\ge\lceil v/4\rceil$. If $4$ does not divide $v$, the inequality is impossible. Attach the paths of Lemma 1 to the $e$ rows of $I(F)$ with $d=k-1$. For $k=1$ attach nothing. The identity and the choice of budget give

$$
\begin{aligned}
\beta_k(H_d)&=de+v-\rho(F),\\
b&=de+\lfloor 3v/4\rfloor.
\end{aligned}
$$

Thus $\beta_k(H_d)\le b$ is equivalent to the perfect code condition. Each original row had degree two, so the attachments preserve the degree bound. They also preserve planarity and bipartiteness. The construction has linear size for fixed $k$.

A four-cycle in $I(F)$ would require two edges of $F$ with the same endpoints, and the attached paths create no cycles. Hence the constructed graph is also four-cycle-free. The [certificate check](#one-exposed-pair-suffices) proves membership in NP and completes the proof.

**Scope.** For nonempty cubic $F$ the left side exceeds the right by $e-v=v/2$. This proves the input-bound conjecture independently of Dean et al. It shares Lemma 1 with the first proof. The [balanced construction](#a-construction-with-extendable-edges) uses neither approach.

### Earlier proofs for k = 2

Dean et al. [3] reduce from Exact Cover by 3-Sets. In their proof of Theorem 7, Bonomo et al. [10] replace each original edge by a graph with eight new vertices and nine edges. For bipartite input, Lemma 1 with $j=d=1$ retains all original edges and adds two vertices and two edges per left vertex. A pendant path creates no cycle but retains every original one. Starting with $I(F)$ ensures the absence of four-cycles.

## When do the two color numbers agree?

Let $H$ be the complement of a bipartite graph $G=(L,R,E)$. Write $N=\lvert L\rvert+\lvert R\rvert$, let $\nu$ be the maximum matching size in $G$ and put $\delta=N-2\nu$. A $b$-coloring is a proper coloring in which each color has a vertex adjacent to a vertex of every other color. Write $\chi_b$ for the largest number of colors in such a coloring.

Each side is a clique in $H$. The two-vertex color classes form a matching in $G$, and every matching gives a coloring by leaving the remaining vertices in singleton classes. Hence $\chi(H)=N-\nu$. By Bonomo et al. [10, Lemma 2], the $b$-colorings correspond exactly to $2$-maximal matchings. Thus

$$
\chi_b(H)-\chi(H)=\nu-\beta_2(G).
$$

**Theorem (equality of color numbers).** Given a co-bipartite graph $H$ with bipartite complement $G$, deciding whether its $b$-chromatic number $\chi_b(H)$ equals its chromatic number $\chi(H)$ is polynomial-time solvable if $G$ has a perfect matching and coNP-complete on arbitrary co-bipartite graphs. Hardness holds even under the promise $\chi_b(H)-\chi(H)\in\{0,1\}$.

Sampaio [15] proved coNP-completeness for general graphs. At $c=1$ the gap is already at most one. His graph is the disjoint union of a bipartite graph and a clique. It can contain an independent triple, whereas the vertices of $H$ partition into two cliques.

### The algorithm and its scope

**Correctness.** For $1\le a\le\nu$, a gap of at least $a$ is equivalent by Lemma 2 to the existence of a $2$-maximal matching of size $\nu-a$. In the [exposed-set test](#algorithms-for-one-or-two-new-edges) take $\lvert X\rvert=\lvert L\rvert-\nu+a$ and $\lvert Y\rvert=\lvert R\rvert-\nu+a$. Negating the test at $a=1$ decides equality. Gaps above $\nu$ are impossible.

**Cost.** There are at most $N^{\delta+2a}$ perfect matching tests, giving an XP algorithm in $a+\delta$. If $G$ has a perfect matching and $n$ vertices per side, the bound is $n^{2a}$. In particular equality is polynomial in this case.

For variable $a$, testing $\chi_b(H)\ge\chi(H)+a$ is NP-complete and W[1]-hard in $a$ already when $\delta=0$ by the [supplied-gap proposition](#when-the-allowed-deficiency-varies). Both hardness results carry over to all co-bipartite graphs.

### Hardness for one extra color

**Build the complement.** Take an $h\times h$ binary matrix $A$ and target $1\le p\le h$ as in the [biclique reduction](#a-construction-with-extendable-edges) [6]. Give $G$ a row $x$, $h$ data rows and $h$ universal rows. Use three column groups $Q,B,D$ of sizes $p,h,h$ respectively. The row $x$ sees exactly $Q$. Data rows see all of $Q$ and $D$. Data row $i$ sees column $j$ of $B$ exactly when $A_{ij}=0$. Universal rows see every column.

Match $x$ into $Q$, data rows to $D$ and universal rows to $B$. Thus $\nu=2h+1$ and $\delta=p-1$. Construction takes $O(h^2)$ time.

**Extract a square.** Consider any nonmaximum $2$-maximal matching. Some column is free, so every universal row is matched. If a data row were free, all $h$ columns of $D$ would have to be matched. At most $h-1$ could be matched to data rows, and $x$ misses $D$. A column of $D$ matched to a universal row would give a three-edge augmentation to a free column.

Thus $x$ is the only free row and exactly $p$ columns are free. Each column of $Q$ sees $x$ and must be matched. A universal mate would give a three-edge augmentation from $x$ to any free column. Hence $Q$ has $p$ distinct data mates. Those rows must miss every free column. The free columns therefore lie in $B$ and together with the mates of $Q$ specify a $p\times p$ all-ones square.

**Construct the matching.** Given such a square, match its $p$ rows to $Q$ and the other data rows into $D$. Match the $h$ universal rows to the remaining $p$ columns of $D$ and the $h-p$ unselected columns of $B$. Only $x$ and the selected columns of $B$ are free.

The row $x$ misses $B$. Every three-edge augmentation would have to go from $x$ through $Q$ and a selected row to a selected column. All such last edges are absent. Thus the gap is one on YES inputs and zero otherwise. A deficient $2$-maximal matching is a polynomial certificate of strict inequality, proving the coNP-completeness claim.

## Consequences and references

**Parameter dependence.** In the [one-extra-color reduction](#hardness-for-one-extra-color) the requested gap $a$ is one and $a+\delta=p$. Thus the gap test is W[1]-hard even in the combined parameter $a+\delta$ by [12]. The XP exponent depends on this parameter. Taking $p\ge2$ already gives hardness without a perfect matching, since $p=1$ only asks whether the matrix contains a one. Adding $p-1$ isolated rows balances the parts without changing $\nu$ or $\beta_2$.

**Planar complements.** For an arbitrary bipartite $G$, the [coloring identity](#when-do-the-two-color-numbers-agree) gives $\chi_b(H)=N-\beta_2(G)$. The [planar corollary](#a-planar-proof-for-the-input-bound) with $k=2$ therefore gives NP-completeness for a supplied color target $N-b$ even when $G$ is planar, subcubic and four-cycle-free. Its complement $H$ is $2P_2$-free, as in [14, Lemma 8]. The one-extra-color proof uses a different construction.

### References

[1] [D. F. Manlove. On the 2-maximal independence number of a graph.](https://www.dcs.gla.ac.uk/~davidm/pubs/6525.pdf#page=8) Glasgow technical report TR-1997-33, §5, p. 8. Revised copy. See also [2].

[2] [D. F. Manlove. Minimaximal and maximinimal optimisation problems.](https://theses.gla.ac.uk/536/) PhD thesis, University of Glasgow, 1998, §5.3.6, printed p. 92, final paragraph.

[3] [B. C. Dean, S. M. Hedetniemi, S. T. Hedetniemi, J. Lewis and A. A. McRae. Matchability and k-maximal matchings.](https://doi.org/10.1016/j.dam.2010.09.006) Discrete Applied Mathematics 159 (2011), 15–22.

[4] [J. E. Hopcroft and R. M. Karp. An $n^{5/2}$ algorithm for maximum matchings in bipartite graphs.](https://doi.org/10.1137/0202019) SIAM Journal on Computing 2 (1973), 225–231.

[5] [N. Robertson, P. D. Seymour and R. Thomas. Permanents, Pfaffian orientations, and even directed circuits.](https://web.math.princeton.edu/~pds/papers/even/paper.pdf) Annals of Mathematics 150 (1999), 929–975, (3.1).

[6] M. R. Garey and D. S. Johnson. Computers and Intractability (1979), problem GT24. See also [R. Peeters (2003), introduction](https://doi.org/10.1016/S0166-218X(03)00333-0) for the balanced decision problem.

[7] [Y. Kobayashi, K. Kurita and Y. Yamaguchi. Finding One Local Optimum Is Easy, but What About Two?](https://arxiv.org/pdf/2507.07524#page=9) Theorem 5, polynomial time for two distinct $k$-maximal matchings at fixed $k$.

[8] [J. Kratochvíl. Regular codes in regular graphs are difficult.](https://www.sciencedirect.com/science/article/pii/0012365X94900264) Discrete Mathematics 133 (1994), 191–205. See also [J. A. Telle, Theorem 5](https://www.cs.helsinki.fi/njc/njc1_papers/number1/reg_paper3.pdf#page=11).

[9] [J. D. Horton and K. Kilakos. Minimum edge dominating sets.](https://doi.org/10.1137/0406030) SIAM Journal on Discrete Mathematics 6 (1993), 375–387.

[10] [F. Bonomo, O. Schaudt, M. Stein and M. Valencia-Pabon. b-Coloring is NP-hard on co-bipartite graphs and polytime solvable on tree-cographs.](https://www.dim.uchile.cl/~mstein/b-colo.pdf#page=4) Algorithmica 73 (2015), 289–305. Lemmas 2–3 and Theorem 7.

[11] [M. Yannakakis and F. Gavril. Edge dominating sets in graphs.](https://doi.org/10.1137/0138030) SIAM Journal on Applied Mathematics 38 (1980), 364–372.

[12] [B. Lin. The parameterized complexity of k-Biclique.](https://arxiv.org/abs/1406.3700) W[1]-hardness of balanced biclique with the target order as parameter.

[13] [Z. Deniz, T. Ekim, T. R. Hartinger, M. Milanič and M. Shalom. On two extensions of equimatchable graphs.](https://arxiv.org/abs/1612.08531) Theorems 2.9–2.10 on the ordinary matching gap.

[14] [J. Ahn, T. Eagling-Vose, F. Lucke, D. Manlove, F. Mendoza Granada and D. Paulusma. Optimal b-Colourings and Fall Colourings in H-Free Graphs.](https://arxiv.org/pdf/2603.26214#page=7) Full version, Lemma 8. [WG 2026, article 2](https://doi.org/10.4230/LIPIcs.WG.2026.2).

[15] [L. Sampaio Rocha. Algorithmic aspects of graph colouring heuristics.](https://theses.hal.science/tel-00759408/file/AlgorithmicAspectsGraphColouring.pdf#page=77) PhD thesis, Université de Nice Sophia Antipolis, 2012, §6.1, printed p. 72, case $c=1$.
