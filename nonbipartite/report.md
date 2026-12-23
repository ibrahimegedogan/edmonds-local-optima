# Simple augmentation in planar graphs with a perfect matching

## Foreword

Can two vertices be left free so that every simple augmentation needs more than $k$ new edges? On a planar graph with a perfect matching (PM), we can decide this in polynomial time for each fixed positive $k$, including three and four. If the input prescribes the two vertices, the algorithm works on every planar graph. Both algorithms are fixed-parameter tractable in $k$, with no degree bound.

A *near-perfect matching* covers every vertex except two distinct ends $x,y$. An augmentation is a simple path from $x$ to $y$ alternating between new edges and matched edges, beginning and ending with new edges. A repair using $j$ new edges has length $2j-1$ and cost $j$.

**Example.** On the path $x-a-z-y$, match $a$ to $z$. Replacing this edge by $xa$ and $zy$ costs two. Attach a disjoint even cycle by edges from $y$ to two consecutive cycle vertices and match the cycle internally. A simple repair still costs two. It cannot enter the cycle without visiting its final vertex $y$ too soon. In [§2.3](#23-remote-edges-really-do-control-extensions) a distant deletion changes the possible cycle matchings while leaving that cost unchanged.

### Proof overview

**Unrestricted ends.** Delete one end $y$ and ask which vertices can be left free by a maximum matching. Toggling even prefixes places every simple augmentation in a [Gallai–Edmonds core](#1-why-the-proposed-leak-is-impossible). A blossom can allow an alternating walk to repeat vertices. This is why the proof preserves simple paths and the [treewidth algorithm](#4-a-bounded-width-solver-that-respects-blossoms) records vertex use.

**Prescribed ends.** An unrelated distant pair cannot answer the question for $x,y$. Keep the union of their short odd paths. [Lemma 4](#61-the-contact-bound) bounds how many vertices of this union can touch one exterior component. Its possible matching completions then fit in a bounded table.

**Two limits.** A [split grid](#7-what-an-ordinary-ball-can-hide) shows why the same argument fails for an ordinary ball. An exterior of $4m^2$ vertices forces every graph preserving all its matching requests to have treewidth at least $m/4-1$. Finally, the [extendability examples](#8-extendability-fails-to-give-the-bipartite-bound) show why the bipartite cost bound fails even when every matching of a prescribed size extends to a PM.

## Statements and conventions

Let $G$ be a finite simple graph on $N=2n$ vertices. Unless stated otherwise assume a PM. Number path vertices from zero and edges from one, starting at $x$. The even edges of an augmentation belong to the matching $M$ and the odd edges lie outside it.

Write $\ell(M)$ for the minimum number of odd edges, with value $+\infty$ if no augmentation exists. Let $R(G)$ be the maximum of $\ell(M)$ over near-perfect matchings. For an integer budget $k\ge1$ put $L=2k-1$. The unrestricted decision $R(G)>k$ asks for a matching exposing just two vertices with no augmentation of length at most $L$. The prescribed decision fixes those vertices. An empty graph or infeasible prescribed pair gives NO.

| Graphs with a PM | Unrestricted | Prescribed ends |
| --- | --- | --- |
| General, $k=1,2$ | P | P |
| General, each fixed $k\ge3$ | NP-complete | NP-complete |
| Bounded treewidth, fixed $k$ | P | P |
| Planar, including nonbipartite, fixed $k$ | P | P |
| Planar bipartite, fixed $k$ | P | P |
| Planar, input $k$ | Open here | Open here |

Section 3 gives the deletion tests and inherited reductions. Section 4 gives the bounded-width test. Sections 5 and 6 treat the two planar questions. [Earlier Theorem 4](../frontiers/report.md) also gives the unrestricted bipartite result. Fixed-parameter tractability in $k$ leaves the polynomial-time question for variable $k$ open here.

The [literature screen](literature.md) gives the sources. We make no priority claim. The planar result concerns matchings one edge short of perfect. The hardness of a supplied size threshold in the [baseline](../matching_note.md) is compatible with it. [Section 9](#9-verification-and-reproduction) distinguishes the 207 formal theorems from the finite experiments.

## 1. Why the proposed leak is impossible

Fix $y$. Removing the edge covering $y$ in a PM shows that $H=G-y$ has matching number $n-1$. Put

$$
\begin{aligned}
D&=\{v\ne y\mid G-\{v,y\}\text{ has a PM}\},\\
A&=N_H(D)\setminus D,\\
C&=V(H)\setminus(D\cup A).
\end{aligned}
$$

Thus $D$ is exactly the set exposable by maximum matchings of $H$. These are the usual [Gallai–Edmonds sets](https://www.kth.se/social/files/568a45dbf2765427a45255e2/GallaiEdmonds.pdf). We only need the following elementary part of the decomposition.

To locate a simple augmentation we first need to know which vertices can occur at even positions.

**Lemma 1 (even prefixes).** Let $H$ be a finite graph and let $M$ be a maximum matching exposing just $x$. Let $D$ be the vertices exposable by maximum matchings of $H$ and $A=N_H(D)\setminus D$. On every simple $M$-alternating path from $x$ in $H$ starting outside $M$, vertices at even distance along the path belong to $D$ and those at odd distance belong to $D\cup A$.

**Proof.** For an even prefix ending at $v$, toggle its edges. Each interior vertex stays matched exactly once. Unless the prefix is empty, $x$ becomes matched and $v$ becomes free. The prefix has even length, so the matching remains maximum. The prefix is simple, which makes these incidence statements valid. Hence $v\in D$. Every odd vertex follows a vertex in $D$ along an edge of $H$.

To discard the remaining vertices we must account for both their matching edges and their possible roles on a repair path.

**Lemma 2 (separation).** Let $G$ be a finite graph of even order with a PM, let $y$ be a vertex and let $H=G-y$. Let $D$ be the vertices exposable by maximum matchings of $H$, put $A=N_H(D)\setminus D$ and let $C=V(H)\setminus(D\cup A)$. Every maximum matching $M$ of $H$ matches $C$ internally. Every simple $M$-augmenting path in $G$ avoids $C$.

**Proof. Exclude a crossing matched edge.** Let $x$ be the unique vertex exposed by $M$ in $H$. No $D$–$C$ edge exists in $H$. If $a\in A$ were matched to $c\in C$, take a neighbor $d\in D$ of $a$. There is a simple even alternating path from the free $x$ to $d$ in $H$. For $d=x$ use the empty path. Otherwise compare $M$ to a maximum matching exposing $d$. Their symmetric difference has a path from $x$ to $d$, since only these two vertices have degree one.

By Lemma 1 this path avoids $c$. It avoids $a$ as well, since $a$ cannot be an end and would have to use its matched edge to $c$. Appending the unmatched edge $da$ and matched edge $ac$ gives a simple even path exposing $c$, a contradiction. Every vertex of $C$ is covered, proving the first assertion.

**Exclude a crossing path.** Delete the last vertex $y$ of a proposed simple augmentation from $x$. The entire remaining path is in $H$ and Lemma 1 applies. In particular the predecessor of $y$ lies in $D$.

Here and below an equals sign between vertices denotes an edge of the matching. The putative route $y-C=\cdots-C-A=D-\cdots-x$ already fails at the **first** vertex after $y$ when viewed in reverse. It would have to be exposable in $H$. This obstruction applies on every graph, including ones with odd cycles and unbounded degrees.

**Restrict and extend.** Let $J=G[D\cup A\cup\{y\}]$. For $x\in D$, restriction to $J$ preserves the **entire family of simple augmenting paths**. Conversely any matching of $J$ with just $x,y$ free extends by any PM on $C$, which exists by Lemma 2. The extended matching is maximum in $H$, so Lemma 2 rules out new paths. In particular the possible costs agree exactly. If desired, applying the same prefix argument from $y$ with $x$ deleted also restricts the opposite parity.

## 2. Separating examples and minimality

### 2.1 A real blossom error at budget four

**Counterexample to walk search.** A planar graph on ten vertices admits a cost-four alternating walk between its free ends although the shortest simple repair costs five.

On $0,\ldots,9$ take the consecutive path, add $1\,9$ and $2\,4$, and match $12,34,56,78$ (here two digits denote the two ends). The free ends are $0,9$. There is a walk

$$
0-1=2-3=4-2=1-9.
$$

It repeats the matched stem in reverse. The shortest simple augmentation is the entire consecutive path, of cost five. The first step forces the stem. Taking $2-4=3$ then traps the path, and after $2-3=4$ simplicity forces the remaining chain. The graph is planar and contains triangle $2,3,4$. Alternate edges along the consecutive path give a PM.

**Minimality.** For lengths one and three a walk between distinct free ends is simple. At length five the two matched steps must be distinct. Reusing the same oriented edge would put a matched edge in the intervening nonmatching position, and reversing it would require a loop. Distinct matching edges have disjoint endpoints. Thus the first false positive can arise at cost four. A real augmentation then costs at least five and uses at least ten vertices. This example attains both minima.

### 2.2 The smallest apparent leak that changes a wrong decision

Use the consecutive path $0,\ldots,11$ with chord $2\,4$, and a disjoint four-cycle $12,13,14,15,12$. Add $(11,12)$ and $(1,13)$. Take $x=0,y=11$. On the path match $(1,2),(3,4),(5,6),(7,8),(9,10)$. The two cycle choices are

- The first matching is $P_0=\{(12,13),(14,15)\}$.
- The second matching is $P_1=\{(12,15),(13,14)\}$.

The drawing puts the cycle along the outside of the long path, with its adjacent ports connected to $1,11$. The chord can be drawn on the other side. A PM uses alternate path edges and either cycle choice.

In $H$, matching $1$ to $13$ would leave $0$ isolated, the odd chain-with-triangle on $2,\ldots,10$ deficient and the remaining three cycle vertices deficient. Thus the cycle is internally matched.

The even alternating prefixes on the path, with both triangle directions, give $D=\{0,2,3,4,6,8,10\}$. The other path vertices of $H$ have only the odd positions before the triangle or on the forced chain. Equivalently, deleting any of $1,5,7,9$ leaves an odd component of $H$ after the cycle is set aside. Hence $A=\{1,5,7,9\}$ and $C=\{12,13,14,15\}$.

With $P_0$ the walk has cost five. Its successive vertices are

$$
0-1=2-3=4-2=1-13=12-11.
$$

The walk repeats the stem. With $P_1$ the detour from 13 to 12 needs two matched steps. In both cases the only way back to 1 after entering 2 is around the triangle and back over the stem, and the direct chain costs six. The shortest walk costs are therefore five and six. **Both simple costs are six.** The edge from 1 into the cycle cannot be taken on the initial visit since 1 was entered on an unmatched edge.

**Minimality.** This is minimum order for two PM choices on $C$ to change a threshold decision made by a walk oracle. An erroneous accepted short walk must touch $C$ if its existence changes under the switch. From $x$ the first entrance into $C$ is on an unmatched edge from $A$, since $C$ is internally matched. The preceding even prefix cannot be simple.

An even alternating prefix of length at most four from a free vertex is simple by the same two-edge argument above. Thus reaching $A$ at even parity requires at least six edges, followed by an entry edge, a matched step inside $C$, and at least one more edge to $y$. The incorrect walk costs at least five.

The genuine simple path then needs at least twelve vertices outside $C$. Two distinct PMs require at least four vertices in $C$. This proves the lower bound sixteen. No simple-cost separator exists at any budget.

### 2.3 Remote edges really do control extensions

Return to the Foreword’s path $x-a-z-y$ and a cycle $c_0,\ldots,c_{2q-1},c_0$ with extra edges $yc_0,yc_1$. Compare deleting $c_qc_{q+1}$ with deleting $c_{q+1}c_{q+2}$. Choose $q>2k+3$, as large as desired. Both graphs are planar, contain the triangle at $y$, and have a PM.

After removing $y$, the three-vertex path supplies $D=\{x,z\}$ and $A=\{a\}$. All former cycle vertices form $C$. Each deletion leaves an even path with a unique PM. The deleted edges are of opposite alternating parities on the cycle, so exactly one PM contains $c_0c_1$.

Both changes are farther than $2k$ from $y$ even before deletion. The induced radius-$2k$ balls coincide, yet the local choice of $c_0c_1$ extends in exactly one graph. The two alternating cycle patterns restricted to the ball also give the corresponding example with both choices extendible before deletion. The true cost with $x,y$ free is always two.

## 3. The general-graph threshold

**Cost identity.** In a finite graph $G$ with a PM, every matching $M$ exposing exactly two vertices has minimum augmentation cost

$$
\ell(M)=\min_{P\text{ a PM of }G}\lvert P\setminus M\rvert.
$$

**Proof.** Flipping a shortest augmentation gives a PM using exactly $\ell(M)$ edges outside $M$. Thus the minimum is at most $\ell(M)$. Conversely $M\triangle P$ consists of one simple augmenting path between the two free ends and possibly alternating cycles. Its path uses at most $\lvert P\setminus M\rvert$ new edges. This proves equality and finiteness.

The identity gives a polynomial verifier by minimum-weight PM, with weights zero on $M$ and one elsewhere. The tests below instead search simple paths explicitly.

**Budgets one and two.** Reject adjacent ends. For one, test a PM of $G-\{x,y\}$. For two, first delete, in that residual graph, every edge $uv$ satisfying

$$
(xu,vy\in E)\quad\text{or}\quad(xv,uy\in E).
$$

A matching using one of these edges augments in length three, and every length-three augmentation uses such an edge. Its two internal vertices are distinct from each other and both ends. A general matching algorithm handles the remaining PM test. Trying all unordered pairs is polynomial.

**Budget three, exact conflict test for a given matching.** Suppose $xy\notin E$ and write $p$ for the mate involution on the covered vertices. Put $T=p(N(x))$ and $U=p(N(y))$. Write $E(T,U)$ for the edges joining a vertex of $T$ to one of $U$. Then

$$
\ell(M)>3\iff E(T,U)=\varnothing.
$$

The sets can intersect. A length-three augmentation puts its matching edge across the two sets, and a length-five augmentation puts its middle edge there.

Conversely let $a=p(b)$ and $d=p(c)$. If $bc$ is matched, then $a=c,d=b$, giving $x-c=b-y$. Otherwise $ab$ and $cd$ are distinct matching edges, since $b\ne c$ and they are not mates. They have four distinct ends and $x-a=b-c=d-y$ is simple.

In particular $a=d$ would force $b=c$, a loop. The test covers all overlaps of the neighborhoods. It tests a supplied $M$ and leaves the search for $M$ to the algorithms below.

**Hardness off the plane.** Membership in NP follows from the identity above or bounded enumeration for fixed $k$. The [baseline theorem and interpolation](../matching_note.md) give NP-hardness for every fixed $k\ge3$ in the unrestricted bipartite PM subclass. The [prescribed reduction in Theorem 5](../frontiers/report.md) gives the corresponding prescribed hardness.

If the input must actually have an odd cycle, take the disjoint union with $K_4$. In a near-perfect matching the two holes must lie in one component, by parity. A pair in $K_4$ augments immediately. Matchings with both holes in the original graph are unchanged for this question. This also works with prescribed original ends. No connected non-bipartite hardness claim is needed.

## 4. A bounded-width solver that respects blossoms

**Logical formulation.** For fixed $k$, a monadic second-order sentence with edge quantification ($\mathrm{MSO}_2$) quantifies a set of edges $M$ and two distinct vertices $x,y$. Enforce zero incident selected edges at the ends and exactly one everywhere else. For each $j=1,\ldots,k$, forbid a tuple of **pairwise distinct** vertices $v_0,\ldots,v_{2j-1}$ starting at $x$ and ending at $y$, with consecutive edges present and membership in $M$ exactly on the even-numbered edges. These are finite incidence formulas. One or both ends can be named by unary predicates.

The [bounded-treewidth model-checking theorem](https://tcs.rwth-aachen.de/users/langer/pub/courcelle-game-theory.pdf) gives time $f(k,w)N$ at treewidth $w$, including [finding a bounded-width decomposition](https://doi.org/10.1137/S0097539793251219). This handles disconnected graphs and arbitrary degrees.

### A direct algorithm with path traces

**Invariant.** The computational checks use the following alternative. Keep named $x,y$ in every bag. Process each edge exactly once. For one fixed choice of matching on the processed edges, store which bag vertices are already covered and the **set of all realizable traces** below. All forgotten vertices must be covered exactly once. The ends may never be covered.

**Trace data.** A trace represents a vertex-disjoint forest of nonempty alternating simple path segments of total length at most $L$, with both ends of each segment in the bag. Include the empty forest. Record total length, the set of bag vertices used internally, and the unordered endpoint pairs with the color (matched or unmatched) of the edge incident at each endpoint.

**Initialization and combination.** Begin with empty coverage and the empty trace. At an edge, choose its matching status, and update coverage, rejecting any matching choice that covers a vertex twice or covers $x$ or $y$. Allow both the empty trace and the single-edge trace of that color. At a join require disjoint covered sets. Combine every pair of traces, allowing intersections only at common endpoints of opposite incident colors. Splice those endpoints, mark them internal, reject cycles and overlength, and collect the resulting traces.

**Forgetting and rejection.** At forgetting, require coverage, discard traces with the vertex as an endpoint and erase it from the internal-vertex record. Reject a matching state as soon as its family contains a segment joining $x$ to $y$ with both end colors unmatched. Keep different families as separate alternatives. Taking their union across different matchings would invalidate the test.

**Correctness.** Child interiors outside a separator are disjoint and no future edge meets a forgotten vertex. Thus all conflicts in joining actual segments occur at visible vertices. The recorded data checks precisely those conflicts, including closure of a cycle.

Conversely cutting a final simple path along a processed edge set gives such a forest, since a dangling end with unprocessed continuation must be in the bag. The same restriction argument for a parent forest proves by induction that the transitions recover all traces. A path between the free ends is immutable once present. At the root a surviving state covers exactly the required vertices and has no short simple augmentation.

**Cost and extension.** All state counts are bounded in $k,w$. A matching choice that covers a specified subset of a bag from outside the graph being searched can be processed as a coverage mask with just the empty trace when no relevant path uses those outside edges. Section 6 verifies precisely that condition.

## 5. Unrestricted planar graphs

**Theorem 3 (unrestricted ends).** Given a finite planar graph $G$ with a PM and an integer $k\ge1$, deciding whether some matching one edge short of perfect needs more than $k$ new edges to augment is FPT in $k$. This includes nonbipartite graphs of arbitrary degree.

**Proof. Test distant ends.** For each $y$, compute $D,A,C$ as in §1. For example, compute feasibility for every deleted pair by a general PM algorithm, and reuse the results across pivots. Run ordinary BFS from $y$. If any $x\in D$ has distance greater than $L$, return YES. A PM after deleting $x,y$ exists, and every augmentation must be at least that long.

**Restrict the search.** Otherwise $D$ lies within distance $L$ and $A$ within $L+1=2k$. By Lemma 2 it suffices to solve on $J$, naming $y$ and letting the other free vertex range over $D$. The induced ambient ball has radius at most $2k$ because shortest paths from its center stay inside.

A planar graph of radius $d$ has treewidth at most $3d$ by the [three root paths per bag construction](https://arxiv.org/pdf/1306.1595#page=14). Thus $J$ has treewidth at most $6k$ by subgraph monotonicity. This argument needs no internal distance bound in $J$.

Apply §4. If every pivot fails, return NO. Restriction, extension and the far-pair test prove both directions.

**Running time.** Using cubic general matching as a conservative cost, all deletion tests take $O(N^5)$ and the remaining work takes $f(k)N^2$ on planar graphs using the one-named-end formula. This proves the claimed classification without asserting the sharper bipartite running time. The argument extends to graph classes of bounded local treewidth with an effective bound.

## 6. Prescribed ends on planar graphs

A far feasible pair *elsewhere* gives no answer about prescribed $x,y$. In particular, a large reachable region can survive the test at the designated pair. The following proof works directly with both ends fixed, for either bipartite or general planar graphs.

### 6.1 The contact bound

To replace an exterior component by a table, we need to bound the number of vertices that can index its entries.

**Lemma 4 (contacts).** Let $d\ge1$ be an integer and $H$ a finite graph to which one can add a new vertex $z$ adjacent to a marked set $T$ while preserving planarity. Fix distinct $a,b$ in $H$. At most $F(d)$ marked vertices are internal to some simple $a$–$b$ path in $H$ of length at most $d$, where

$$
\begin{aligned}
F(1)&=0,\\
F(d)&=2(d-1)+\binom{2d}{2}F(d-1)\quad(d\ge2).
\end{aligned}
$$

**Proof.** A path of length one has no interior. For $d\ge2$ we find a set meeting every relevant interior and then shorten the paths.

**Find the set.** Among such paths with a marked internal vertex, take a maximal internally vertex-disjoint subfamily. Three of them would give a subdivision of $K_{3,3}$ in $H+z$. Use $a,b,z$ on one side and one marked internal vertex per path on the other. The two pieces of each path and the edge from its mark to $z$ supply the nine internally disjoint links. Hence the chosen union $W$, including $a,b$, has at most $2d$ vertices.

**Shorten at a meeting.** At most $2(d-1)$ internal marks lie in $W$. For a remaining mark $u$, choose a witnessing path. Maximality forces an internal encounter with $W$. Take the consecutive visits to $W$ immediately before and after $u$. The two visited vertices are distinct by simplicity and their subpath has length at most $d-1$, since at least one other nonempty piece exists.

Apply induction in the **same** $H$ with the same apex $z$ to each possible unordered pair of visits. Summing over the pairs proves the recurrence. The case of no witnessing paths is immediate.

### 6.2 Which part of the graph to keep

**Theorem 5 (prescribed ends).** Let $G$ be a finite planar graph, let $x,y$ be distinct vertices and let $k\ge1$ be an integer. It is FPT in $k$ to decide whether a matching exposing exactly $x,y$ admits no augmenting path using at most $k$ new edges. No PM promise is necessary if absence of augmentation counts as infinite cost. In particular both bipartite and general planar PM graphs admit a polynomial test for every fixed budget.

**Proof plan.** Apply Lemma 4 after contracting each connected exterior component. Record the feasible choices at those contacts and prove that the tables fit together in a bounded-width decomposition.

Reject adjacent ends. Let $S$ consist of $x,y$ and all vertices on any simple odd $x$–$y$ path of length at most $L$, ignoring matching status. If there are no such paths, test a PM after deleting the ends. Otherwise $H=G[S]$ is connected and has radius at most $L$ from $x$. Every short augmentation, for **every** matching with these ends, lies entirely in $H$.

For each connected component $K$ of $G-S$, contract $K$ to one vertex $z_K$, deleting all other exterior components for the moment. Its neighbors in $S$ form $T_K$. Apply Lemma 4 to $H$ with that apex. Every member of $T_K$ other than the prescribed ends is internal to a witnessing path. Consequently

$$
\lvert T_K\rvert\le b=2+F(L).
$$

This bound is independent of degree, face length, and the size or treewidth of $K$. The proof handles cut vertices and repeated appearances on a face boundary because it uses contraction.

To obtain $S$ in polynomial time at fixed $k$, enumerate the bounded simple paths. For an FPT implementation, first restrict to the ambient radius-$L$ ball of $x$ and handle $y$ outside it by the no-path case. On this width-$3L$ ball, test each proposed member by the §4 incidence formula for existence of a simple odd path through that vertex, omitting the matching predicates. This costs $f(k)N^2$. The experiments use enumeration.

### 6.3 Exact completion and treewidth

For each $U\subseteq T_K\setminus\{x,y\}$ form $G_{K,U}=G[K\cup U]-E(G[U])$. Record one Boolean value per subset by the rule

$$
Q_K(U)=1\iff G_{K,U}\text{ has a PM}.
$$

The edge deletion ensures that every selected terminal really is matched into $K$. Search on $H$ for an internal matching and one accepted subset per component. The subsets must be disjoint. Each vertex in $S-\{x,y\}$ is covered exactly once, either internally or by a subset. Leave $x,y$ free. Forbid short simple augmentations on the true edges of $H$ using the internal matching.

**Project and assemble.** Restricting any witness supplies such data. Conversely combine the chosen internal edges and independent table witnesses. The resulting near-perfect matching has exactly the tested short paths by the definition of $S$. Empty tables and components with no contacts are covered by this rule.

**Expand the bags.** Contract all exterior components simultaneously. The resulting simple planar graph has radius at most $L+1$ on the component of $H$. Isolated exterior components have been checked separately. In a width-$3(L+1)$ decomposition replace every occurrence of $z_K$ by **all** of $T_K$.

The old subtree of each terminal meets each new subtree added to it in a bag for the corresponding incidence edge. Thus running intersection survives, every table scope is together in a bag, and bag size is at most $b(3(L+1)+1)$.

Extra clique edges used to find a decomposition are bookkeeping only. They cannot be used as matching or path edges. Assign each table to one bag and use the coverage transition in §4. No two tables need share a new apex.

**Running time.** There are at most $2^b$ subsets per component. With cubic matching the PM table work is at most

$$
2^b\sum_K O\big((\lvert K\rvert+b)^3\big).
$$

The remaining decomposition and search costs are $f(k)N^{O(1)}$. Together with the projection and assembly argument this proves Theorem 5.

### 6.4 Implications for attempts at planar hardness

The conflict test of §3 permits local forbidden pairs. An attempted reduction could try to transmit many bits between them through a remote PM instance. With one pivot free to choose, Lemma 2 removes $C$ entirely after a far-pair test. With prescribed ends, each remaining component has a bounded table on the short-path union.

Many different faces and many tables at a high-degree vertex are allowed simultaneously by the bag replacement argument. This rules out NP-hardness for any fixed budget in these planar classes unless P equals NP. No conclusion rests on a crossover impossibility or on a sign assumption for a Pfaffian.

The next section shows why bounding the attachment count for an arbitrary radius ball would have been a false step.

## 7. What an ordinary ball can hide

**Theorem (split-grid exterior).** For every pair of integers $m,k\ge1$ there exists a finite planar graph $G$ with a perfect matching and a vertex $y$ such that the exterior of the closed ball $B=B_G(y,2k)$ has a component $K$ of $4m^2$ vertices. The component is exactly $C\setminus B$, where $C$ consists of the vertices of $G-y$ that are neither exposable by a maximum matching there nor adjacent to an exposable vertex.

The boundary in $B$ consists of $m$ left and $m$ right terminals. A matching can cover $K$ and precisely a requested subset of the terminals exactly when the request contains equally many of each label. Every finite simple graph $H$ with these distinct terminals and any internal vertices that realizes exactly the same requests satisfies

$$
\operatorname{tw}(H)\ge m/4-1.
$$

Here a realization covers all internal vertices and exactly the requested terminals. The replacement may contain terminal edges and need not be planar.

**Proof plan.** Route each balanced request in the split grid. Then compare two matchings in an arbitrary replacement. Their disjoint paths force any separator that balances the terminals to be large.

### Construction and signature

Use a rectangular grid of $2m$ rows and $m$ columns with arcs right and down. Split each grid point into an input and output connected by an edge. Replace every arc by an undirected edge from output to input. Incoming directions are consecutive in the rotation at each point, as are outgoing directions, so the split graph $K$ is planar. There are $2m\cdot m\cdot2=4m^2$ split vertices. Pairing each input to its output gives a PM.

Attach left terminals $l_i$ to the first input in row $i$ and right terminals $r_i$ to the last output in row $m+i$, for $1\le i\le m$. A subset $U$ is feasible if there is a matching covering all of $K$ and precisely $U$ among the terminals. Then

$$
U\text{ feasible}\iff \lvert U\cap\{l_i\}\rvert=\lvert U\cap\{r_i\}\rvert.
$$

**Count and route.** The grid has equal shores and left terminals are on the output shore. Covering all grid vertices forces the two terminal counts to agree. For sufficiency, take selected row indices in increasing order on each side. Route the $j$-th selected source along its row to column $m+1-j$, then down to the $j$-th selected target row, then right to its end.

Earlier paths descend farther right and leave the grid on higher rows. Thus later incoming horizontal runs stop before earlier vertical runs, and later vertical runs lie left of earlier outgoing runs. Rows and columns of turns are distinct. These directed paths are vertex-disjoint. Use the terminal edges and arc edges along each route and the input-output edges elsewhere. Every split vertex is matched once.

**Place the grid outside the ball.** Start with $x-a-z-y$. Put the $2m$ terminals at the ends of internally disjoint arms of length $2k$ from $y$, drawn in their outer facial order around the rectangle. Within each side pair consecutive arms in disjoint pairs, leaving the last unpaired for odd $m$. Join the first vertices of each pair. These edges lie in the intervening wedges at $y$. For $m\ge2$ this creates triangles.

**Identify the exterior.** After deletion of $y$, the arms and grid admit a PM using consecutive edges within each even-order arm and the default grid PM. They constitute $C$, while $D=\{x,z\},A=\{a\}$. The split grid is precisely $C-B$. All terminals have distance $2k$, and all grid vertices have greater distance.

**Realize requests from the ball.** Within the ball, either match both arms separately or use their joining edge and match positions $2,\ldots,2k-1$ on each, leaving just their terminal ends to the grid. Thus even the choices accessible from inside the ball can impose an unbounded count constraint.

The surrounding graph has a PM by matching $xa$ and $zy$ and taking the independent arm and grid matchings. For $m\ge2$ it is nonbipartite.

### Lower bound for graph replacements

**Force disjoint links.** Suppose a graph $H$ with the same labeled terminals and arbitrary internal vertices preserves this feasibility relation in the sense of [matching mimicking networks](https://arxiv.org/abs/1802.00084). Fix a matching covering the internal vertices and no terminals. Compare it with a matching for any feasible $U$. Their symmetric difference contains disjoint simple paths pairing up $U$. Each path joins a left to a right terminal. Otherwise toggling that path alone in the first matching would realize a forbidden same-side pair. Thus for **every** pair of equisized selections on opposite sides the replacement supports that many vertex-disjoint links between them.

**Choose a separator.** In a width-$w$ decomposition some bag $Z$ of size at most $w+1$ leaves each component with at most $m$ terminals. To see this, assign each terminal to one containing bag and take a weighted centroid of the decomposition tree. Subtrees of vertices outside the centroid bag in one graph component lie in one tree branch.

**Group the components.** Suppose $\lvert Z\rvert<m/4$. Group components of the remainder into two collections $P,Q$ each with at least $m/2$ terminals. Use one component of size between $m/2$ and $m$ in terminal count if present, or accumulate smaller ones up to $m/2$, stopping at the first crossing. The chosen group has at most $m$ and the other has more than $3m/4$.

**Select opposite labels.** One side of the terminal labeling has at least $m/4$ representatives in $P$. If $Q$ has at least $m/4$ of the opposite label, take those two selections. Otherwise that opposite label has more than $m/2$ representatives in $P$ and the first label has more than $m/4$ in $Q$. In either case choose $\lceil m/4\rceil$ of each opposite label separated by $Z$. All their disjoint links must meet $Z$, a contradiction. Thus $w+1\ge \lvert Z\rvert\ge m/4$, proving the claimed treewidth bound.

The argument concerns exact terminal behavior under all exterior requests. It does not preclude compression by a formula, or discarding $C$ by §1.

## 8. Extendability fails to give the bipartite bound

Use [Plummer's convention](https://www.sciencedirect.com/science/article/pii/0012365X80900370) of a connected graph admitting an $r$-matching with every such matching contained in a PM, in the range $1\le r\le n-1$. The bound $\lceil n/(r+1)\rceil$ already fails for a planar graph at $r=1$.

**Proposition (extendability).** For each integer $r\ge1$ there is a connected $r$-extendable graph on $2n=4r+4$ vertices, meaning that it admits an $r$-edge matching and every such matching extends to a perfect matching. Some matching one edge short of perfect needs three new edges to augment, exceeding $\lceil n/(r+1)\rceil=2$. For $r=1$ a planar example of order eight has maximum cost exactly three, and no smaller eligible graph violates the bound.

**An eight-vertex example.** Use vertices $0,\dots,7$ and exactly the union of these perfect matchings (each two-digit entry is an edge).

$$
\begin{array}{c|cccc}
P_1&01&24&36&57\\
P_2&04&16&23&57\\
P_3&02&16&37&45.
\end{array}
$$

This is a subdivision of $K_4$ with branch vertices $0,2,4,3$ and subdivided links $0-1-6-3$ and $4-5-7-3$. The triangle $0,2,4$ remains. Every edge lies in a displayed PM.

**Compute the cost.** Take $M=\{01,23,45\}$ exposing $6,7$. Their neighborhoods are $\{1,3\},\{3,5\}$. No matching edge links those neighborhoods. The path $6-1=0-2=3-7$ costs three.

**Prove minimality.** Every nonempty near-perfect matching in a 1-extendable graph shares at least one edge with some PM, so §3 gives cost at most $n-1$. Hence here $R=3>2$. For $n=2,3$ the same upper bound precludes a failure at $r=1$, proving order minimality for that parameter.

**A family for every $r\ge1$.** Make an independent set $T$ of size $r+2$, a clique $S$ of size $3r$, and two nonadjacent vertices $x,y$. Join $T$ completely to $S\cup\{x,y\}$. These are all the edges. The graph has $n=2r+2$. It admits an $r$-matching from $T$ into $S$.

**Extend any matching of size $r$.** Given an $r$-matching, let $q$ be the number of edges from the ends to $T$, $a$ the number between $T$ and $S$, and $h$ the number internal to $S$. Since $q+a+h=r$, there are $2+h$ free vertices of $T$. Match the $2-q$ free ends to distinct ones. The remaining $h+q$ vertices of $T$ can be matched into $S$, which has $3r-a-2h=2r+q-h$ available. The unused $2(r-h)$ vertices of $S$ pair internally. This proves extendability.

**Force cost three.** Match all of $T$ into $S$ and pair the rest of $S$ internally, leaving $x,y$ free. The ends are nonadjacent and no matched edge lies within their common neighborhood $T$. This excludes costs one and two. Two distinct mates of vertices of $T$ lie in the clique. Their joining edge gives cost three. Thus $R\ge3$ while the proposed upper bound is two for every member.

## 9. Verification and reproduction

### Correspondence with Lean 4

The completed development comprises **207 theorems**. The [Blossom library](lean/README.md) contributes 127 and the [Section7 library](lean/Section7/README.md) contributes 80. They formalize the combinatorial results on blossoms, matching completion, split grids, treewidth and extendability.

**Simple paths.** For a matching exposing exactly $x,y$, [separation](lean/BlossomMatching.lean#L146) and [non-leakage](lean/NoLeak.lean#L71) yield [the same paths](lean/NoLeak.lean#L123) on restriction. For a feasible pair the [attainable costs](lean/NoLeak.lean#L175) include infinity when no path exists. The [pivot alternative](lean/SmallBudgets.lean#L141) uses a positive budget.

**Prescribed ends.** The [contact bound](lean/PlanarContact.lean#L73) assumes exclusion of a $K_{3,3}$ minor. For distinct ends the [bounded tables](lean/Completion.lean#L216) preserve the decision. The [bag construction](lean/Contraction.lean#L136) takes an incidence decomposition with bag size at most $3(L+1)+1$ as input and bounds the enlarged bags by $(2+F(L))(3(L+1)+1)$.

**Lower bounds.** For positive $m,k$ the [grid order](lean/Section7/src/ArmChoices.lean#L148) and [combined theorem](lean/Section7/src/ArmChoices.lean#L163) give the exterior, its complete signature and $m\le4(\operatorname{tw}(H)+1)$ for every exact replacement. The [eight-vertex example](lean/Extendable.lean#L90) and the [family for every positive parameter](lean/Family.lean#L198) establish the combinatorial failures in §8.

The drawings and geometric planarity arguments, the planar radius theorem, model checking, running times and complexity classifications remain external. The remote-edge example in §2.3 is a manuscript argument. The finite experiments below are separate from these formal results.

### Reproduction

The experiments test the proof mechanisms independently. They do not establish the asymptotic claims. All scripts use simple undirected graphs and integer labels. To reproduce from this directory with CPython 3.12, use a separate environment with the [pinned packages](requirements.txt), or reuse the prepared sibling dependency directory read-only.

~~~powershell
$python = "$HOME/AppData/Roaming/uv/python/cpython-3.12.13-windows-x86_64-none/python.exe"
$env:PYTHONPATH = (Resolve-Path ../frontiers/.deps).Path
$env:PYTHONUTF8 = 1
foreach ($name in 'verify','stress','examples','minimal','extend') {
    & $python -B -u "$name.py" 2>&1 | Tee-Object -FilePath "$name.log"
    if ($LASTEXITCODE -ne 0) { throw "Check failed in $name" }
}
~~~

Use normal assertion-enabled Python. The run here used CPython 3.12.13, NetworkX 3.7 and PySAT 1.9.dev27. The read-only dependency directory contains Windows CPython 3.12 binaries. For a fresh environment use `python -m pip install -r requirements.txt`, set `$python` to that environment's interpreter and omit the path override.

### Oracles and implementations

The script [`check.py`](check.py) recursively enumerates residual PMs. Its cost oracle searches explicit simple vertex sequences, retaining the entire used set. Only the negative controls in §2 deliberately allow repetitions.

For SAT, require exactly two free flags and exactly one free flag or incident matching edge per vertex, meaning the local Boolean list consists of that vertex's flag and its incident edges. For every simple odd path with $2j$ vertices insert the clause forbidding both end flags and all even-position edges simultaneously when $j\le k$. Odd edges are then forced absent by the matching constraints.

Threshold switches select the active clauses. Each solver first runs without prescribed ends or matching restrictions for each budget. Further calls fix ends, and selected controls also fix the matching. Each SAT model is checked with simple-path search. The two engines are CaDiCaL 1.9.5 and Glucose 4.

The script [`torso.py`](torso.py) implements both algorithms and §4's trace operations. For small graphs it uses a min-fill ordering and enumerates short paths to find $S$. The proof of FPT uses bounded-width decompositions and bounded-width membership queries instead. The heuristic is exact for the decision but has no asserted width guarantee.

### Enumeration and stress tests

The script [`verify.py`](verify.py) and [log](verify.log) cover **724** PM graphs including **602** planar non-bipartite and **83** planar bipartite cases. They include the small graph atlas, wheels, odd cycles with leaves, triangles and triangulations, exterior components, and nonplanar controls including Petersen.

The run enumerated **31,197** near-perfect matchings and **476,919** simple augmentations. It checked both endpoint decompositions on every augmentation, the rectangle on every matching, 42,444 small-budget deletion decisions, 1,448 unrestricted localization decisions at budgets three and four, and 5,780 prescribed decisions.

There were 429 pivots with edges from $y$ to $C$ and from $C$ to $A$ somewhere in the graph. None gave a path through $C$. Both solvers together made 175,568 calls.

The script [`stress.py`](stress.py) and [log](stress.log) compare every pair at budgets three and four on another batch of 280 planar bipartite and 110 planar non-bipartite cases. Sixteen additional graphs with long exterior paths, through 58 vertices, test the specified ends and unrestricted SAT. For these larger cases a feasible far pair can certify unrestricted YES directly.

There were **33,142** prescribed decisions, 780 unrestricted localization decisions and 67,908 solver calls. Both graph batches are seeded tests, with no assumption of pairwise nonisomorphism across batches.

### Constructions and controls

The script [`examples.py`](examples.py) and [log](examples.log) check the two minimal walk failures with unrestricted, pair-fixed and matching-fixed calls, remote changes for $k=3,4$, every terminal subset on the four grids $m=2,3,4,5$ (1,360 masks), and the extendable family. All 18 single edges at $r=1$ and all 741 two-edge matchings at $r=2$ in that family were extended by PM tests. The larger family checks verify the displayed witness directly.

The script [`extend.py`](extend.py) and [log](extend.log) are the initial small-graph probe. The first coordinate records the largest consecutive extension level checked. At level zero the second is a sentinel. A negative second coordinate records a counterexample found early. Its magnitude gives the witness cost. A positive coordinate records an exhaustive maximum. The script [`minimal.py`](minimal.py) and [log](minimal.log) search unions of three PMs extending the three specified matching edges, then check the best planar and nonplanar examples with both solvers. Order minimality follows from the proof in §8.

Planarity tests use `networkx.check_planarity` and `cert.check_structure()` on positive embeddings, with exact maximum-cardinality PM checks. The random probe in `extend.py` works on general graphs without a planarity filter. The separate [literature search](literature.md) records database coverage and limitations.

**Remaining questions.** The fixed-budget planar classifications above are settled by the proofs. This investigation leaves open the variable-budget planar classification, sharper dependence on $k$ for the prescribed algorithm, and an optimal replacement for the failed general extendability bound.
