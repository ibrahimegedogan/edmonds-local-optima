# Matchings within two steps of the maximum radius

## Foreword

Suppose a maximum matching has $n$ edges. Can a smaller matching force every augmenting path to use at least $n-1$ new edges? We can decide this in polynomial time on any finite simple undirected graph. The key is to look one edge short of maximum. At that size a long shortest augmentation means that **every** maximum matching shares at most one edge with the proposed witness.

Let $G$ have $N$ vertices, matching number $n=\nu(G)\ge2$ and deficiency $d=N-2n$. At radius $n-2$, a **strict drop** means that some matching smaller than $n$ meets the path restriction. The **full decision** takes a nonnegative integer budget $b$ and asks whether a matching meeting the restriction has size at most $b$. Maximum matchings satisfy it vacuously.

An augmenting path is a simple path between distinct uncovered vertices, called *holes*. It alternates between new and matched edges, starting and ending with new edges. An augmentation with $j$ new edges has $2j-1$ edges in all. Write $\ell(M)$ for the minimum number of new edges on such a path for $M$, with value $+\infty$ for maximum matchings.

**Example.** On the path $1,2,3,4$, the middle edge alone forms a matching $W$. Replacing it with both end edges costs two. The unique maximum matching avoids $W$. Add the edge joining vertices 1 and 4 and the cost falls to one. A new maximum matching contains $W$, although the old one still avoids it. Comparing with just one maximum matching can therefore miss the cheapest augmentation.

## 1. Result and scope

For a radius $r\ge0$ define the minimum size and the largest shortest augmentation cost one edge below maximum by

$$
\begin{aligned}
\beta_r(G)&=\min\{\lvert M\rvert\mid\ell(M)>r\},\\
R(G)&=\max_{\lvert M\rvert=n-1}\ell(M).
\end{aligned}
$$

We use $R=0$ if $n=0$ when discussing the general definitions. Write $c$ for the slack, with $1\le c\le n$, and set $r=n-c$ and $h=c-1$. A drop means $\beta_r<n$. We abbreviate perfect matching as PM. A near-PM leaves one hole at odd order or two at even order. Contractions may create parallel edges, which may retain their original identities.

**Theorem (distance two).** Let $G$ be a finite simple undirected graph on $N$ vertices with maximum matching size $n\ge2$ and arbitrary deficiency. Let $\beta_{n-2}(G)$ be the minimum size of a matching for which every augmenting path uses at least $n-1$ new edges. Given a nonnegative integer $b$, one can decide $\beta_{n-2}(G)\le b$ in deterministic polynomial time.

For $n=2$ the value is zero. For $n\ge3$ it is $n-1$ if some matching of size $n-1$ shares at most one edge with each maximum matching, and $n$ otherwise. In the unit-cost word model with indexed storage and cubic-time matching, $O((N+1)^{42})$ operations suffice.

### Proof overview

**Reduce the size and the deficiency.** A shortest flip cannot lower the next augmentation cost. Section 2 uses this fact to obtain a witness of size $n-1$ and to express the cost exactly as a maximum overlap. Capping vertices with equal neighborhoods then bounds the deficiency whenever a witness exists.

**Find the part that needs a search.** An edge is *allowed* if some maximum matching contains it. Other edges are *forbidden*, but a witness may select them. Once we handle witnesses with at most one allowed edge, independence of perfect matching choices confines all selected allowed edges to one component. The [localization argument](#8-from-arbitrary-graphs-to-an-elementary-problem) reduces its exterior to choices at sets of attachment vertices, called ports. A separate [deficient region](#9-bounding-the-deficient-component) has bounded order.

**Divide the component.** Sections 3–5 bound the ways to expose vertices and use a weighted PM dual to find cuts. The [slice argument](#6-why-a-slice-has-at-most-twelve-vertices) and [chain construction](#7-from-splits-to-a-chain) let us pair at most 12 vertices at a time and track at most 16 allowed edges across a cut. A PM crosses each such cut once, so its crossing edge tells us which interior and exterior choices can coexist. Section 10 combines the tests and bounds their cost.

The correct bound on the number of available ports of an active ordinary pocket is **five**. The [four- and five-port examples](#11-counterexamples-and-the-next-slack) disprove the earlier cutoff of three. The [implementation and verification record](#12-verification-record-and-reproduction) separates the affected programs and finite searches from the proof. The [completed Lean formalization](#13-lean-4-readiness) also proves sharper bounds for split-free pieces.

### Which parameters are fixed?

The table concerns the full decision. The general case allows arbitrary deficiency. A YES order refers to a graph admitting a strict drop, which is the relevant question for a budget below $n$ in the two-value range. A matching-covered graph is connected and every edge lies in a PM. A brick is a nonbipartite matching-covered graph with no nontrivial tight cut.

| Input promise | $c=1$ | $c=2$ | Each fixed $c\ge3$ |
| --- | --- | --- | --- |
| General | P | P | In NP, open here |
| Has a PM, forbidden edges permitted | P | P | In NP, open here |
| Matching covered | No drop for $n>1$ | P | In NP, open here |
| Planar, with or without a PM | P | P | In NP, open here |
| Bricks | No drop | P | In NP, open here |
| Bipartite, including planar bipartite | P | P | P by §10 |
| $n<2c-1$, fixed $c$ | P | P | P by a finite kernel |

At $c=2$ even planar nonbipartite matching-covered graphs have unbounded YES orders. For bricks the original slice proof excludes orders above 12. The archived searches excluded 10 and 12, and the completed bicritical proof gives the bound **8** independently. At $c=3$ the saved bricks include YES orders 12, 14 and 16.

“Open here” describes the scope of this investigation and its [literature review](literature.md). It implies no claim of priority or impossibility. The [subsequent general-graph result](../top_end_c3/report.md) proves both decisions polynomial for every fixed $c\ge1$. Its exponent depends on $c$, giving XP. Fixed-parameter tractability in $c$ on general graphs remains open here. Fixing the radius instead of its distance from the top changes the problem.

## 2. Path charging, overlap and twins

To decide strict drop by testing just one size, we need a way to increase a matching without losing its lower bound on augmentation cost.

**Lemma (size and overlap).** Let $G$ be a finite simple graph with maximum matching size $n\ge1$ and $1\le c\le n$. Set $r=n-c$. Write $\ell(M)$ for the least number of new edges on an augmenting path, or $+\infty$ at a maximum matching. A matching of size below $n$ with $\ell(M)>r$ exists exactly when some matching $W$ of size $n-1$ shares at most $c-1$ edges with every maximum matching. If $n\ge2c-1$, every such nonmaximum matching has size $n-1$.

**Proof.** We count disjoint improvements, then compare a shortest flip with a maximum matching of greatest overlap.

**Charge the paths.** Each nonempty component of a symmetric difference of matchings is an alternating path or cycle. If the sizes differ by $q>0$, at least $q$ components augment the smaller matching. When $\lvert M\rvert=n-q$ and $\ell(M)>r$, comparison with a maximum matching gives

$$
q(r+1)\le n.
$$

All counted new edges are distinct edges of the maximum matching. If $n\ge2c-1$, then $2(n-c+1)>n$, forcing $q=1$.

**Increase the size.** For any radius, two successive shortest flips of costs $a,b$ increase the size by two. The first and last matchings differ on at least two disjoint paths augmenting the first. These use at most $a+b$ new edges together, so $2a\le a+b$ and $b\ge a$. If the first flip reaches maximum the next cost is infinite. Iterate to size $n-1$.

**Compute the cost.** For $\lvert M\rvert=n-1$ a shortest flip gives a maximum matching retaining exactly $n-\ell(M)$ edges of $M$. Thus the maximum overlap is at least $n-\ell(M)$.

Conversely, choose a maximum matching $F$ of greatest overlap. An augmenting component uses only edges of $F\setminus M$ as new edges, so $\ell(M)\le n-\lvert M\cap F\rvert$. Together these inequalities yield

$$
\ell(M)=n-\max_{F\text{ maximum}}\lvert M\cap F\rvert.
$$

Hence a drop is equivalent to $R\ge n-c+1$, or to a size-$n-1$ witness $W$ with score $\max_F\lvert F\cap W\rvert\le h=c-1$. This proves the lemma. In the four-vertex example the score rises from zero to one. At $c=1$ the added edge destroys the witness. At $c=2$ the radius is zero and even the empty matching qualifies.

**Test the score.** Among maximum-cardinality matchings maximize the indicator weight of $W$. An edge $xy$ is allowed exactly when $\nu(G-x-y)=n-1$. At $c=1$ test whether the forbidden edges support $n-1$ disjoint edges. At $c=2$ the score condition excludes exactly the pairs of distinct selected edges that can occur together in a maximum matching.

### Capping equal neighborhoods

**Preserve costs.** The endpoints of a maximum matching form a vertex cover of size $2n$. Outside it, group the independent vertices by their open neighborhoods. For each neighborhood $L$ retain at most $\lvert L\rvert+2$ copies. At most $\lvert L\rvert$ copies can be matched, so we can relabel any matching onto retained copies.

A simple augmenting path uses only matched copies and at most two additional endpoints. Relabel those endpoints while preserving the matching. Conversely every retained path was available before deletion. All attainable sizes and shortest costs survive, including infinity. This kernel has at most $2n+(2n+2)2^{2n}$ vertices. For $n<2c-1$ its size is bounded in terms of $c$, so enumerate matchings there. At radius zero use the empty matching directly.

**Cap simultaneously.** The argument applies to disjoint classes of false twins, vertices with identical open neighborhoods. For the large case cap classes of degree at most $2h+2$. Equal neighborhoods after capping were equal before capping, since each deleted copy has a retained representative with the same incidences.

If a class loses a neighbor, its own size is at most the degree of that deleted neighbor. The neighbor's class still supplies at least that many retained neighbors. Thus every surviving neighborhood of size at most $2h+2$ has multiplicity at most its size plus two.

**Locate the neighbors of exposed vertices.** Suppose $n\ge h+2$ and a witness survives. Index a shortest augmenting path by $0,\ldots,2j-1$, where $j\ge n-h$. Besides its ends there are $d$ other exposed vertices in the capped graph. They cannot see one another or either end, since $\ell\ge2$.

A neighbor at index $2i$ gives a path costing $i+1$ new edges to the left end. At $2i+1$ the cost to the right end is $j-i$. Each parity therefore permits at most $j-(n-h)+1$ positions. There are $2(n-j)$ off-path matched vertices. All $d$ neighborhoods lie in one set of at most $2h+2$ vertices. Counting the subsets and using the largest quota gives

$$
d\le(2h+4)2^{2h+2}.
$$

**Distinguish the two deficiency bounds.** At $h=1$ the coarse bound is $6\cdot16=96$. Summing the individual quotas over subsets of four vertices gives $\sum_{i=0}^4\binom4i(i+2)=64$. The formal decision uses 64. For $n\le2$ the size-$2n$ cover argument after capping also makes 96 safe, since every outside neighborhood has degree at most four. Neither number measures the size of the deficient region in §9.

## 3. Matching facts and the exposure bound

We use finite-dimensional linear programming duality, elementary graph theory and linear algebra. The decomposition below identifies where a maximum matching can leave a vertex exposed. We then count the exposures that require giving up many matched edges.

### Gallai–Edmonds decomposition

**Count odd components.** For any graph $L$, the deficiency is the maximum of $o(L-X)-\lvert X\rvert$ over vertex sets $X$, where $o$ counts odd components. The lower bound counts components that cannot receive a matching edge from $X$.

**Choose a largest maximizer.** For the converse, take a maximizing $X$ of largest cardinality. All remaining components are odd, since adding one vertex from an even component would preserve or improve the objective.

Each remaining component $Q$ is factor-critical, meaning $Q-x$ has a PM for every $x$. Indeed, by induction on graph order, failure in $Q-x$ yields a set $Y$ in it with at least $\lvert Y\rvert+2$ odd components by parity. Adding $Y\cup\{x\}$ to $X$ preserves or improves the objective, a contradiction. The empty graph starts the induction.

**Assign the rows.** Call vertices of $X$ rows and the remaining components columns. Every subset of $X$ sees at least as many components, since removing that subset from $X$ loses at most its neighbors from the count. Match $X$ to distinct components and complete internally by factor-criticality. The bipartite matching assertion follows by searching alternating paths from unmatched rows. Failure to reach a free column exhibits more reachable rows than neighboring columns.

**Identify the exposable vertices.** Starting with this assignment, begin at all unused columns, traverse nonassignment edges to rows and assignment edges back to columns. Let the reached columns have union $D$, the reached rows be $B$, and the rest of the vertices be $C$. A reached column can be made unused by flipping its search path, hence every one of its vertices is exposable.

Every maximum matching attains the component lower bound, so must assign each row to a distinct column, leave just one hole in each unused column, and cover the rest. No reached column sees an unreached row. All unreached rows therefore saturate all unreached columns, which proves that $D$ is exactly the set of exposable vertices and $B=N(D)\setminus D$. In particular $C$ has a PM.

**Force a contact.** Each nonempty subset of $B$ sees strictly more components of $D$ than its size. In addition to its assigned columns there is an entering search edge from outside those columns on a first visit. There are $k=\lvert B\rvert+d$ components of $D$ by the assignment count. Strict surplus lets one force any specified row-to-component edge, or avoid any one column, by deleting the prescribed row and column as appropriate and using the same matching criterion.

Each internal edge $xy$ of a factor-critical component can occur in a near-perfect matching. Start with a PM after deleting $x$, replace the edge at $y$ by $xy$ and expose its old mate.

### Exposure costs

To bound the possible neighbors of one hole, we need to count how many choices for the other hole can keep every overlap small.

**Exposure lemma.** Let $L$ be a finite graph of order $2m+1$ and let $M$ be a matching covering every vertex except $z$. For an integer $h\ge0$, at most $2(h+1)$ vertices $x$ have the property that $L-x$ has a perfect matching (PM) and

$$
\max_{F\text{ PM of }L-x}\lvert F\cap M\rvert\le h.
$$

**Proof.** We assign each exposable vertex an upper bound on the number of pairs of $M$ that must be lost to expose it. We first work inside one factor-critical column and then pass from column to column.

**Grow an ear.** In a factor-critical graph grow an odd set containing $z$, closed under mates, beginning with $\{z\}$. A factor-critical graph is connected, since a second component would have to be both even and odd as the deleted vertex varies. To enlarge the set, take a boundary edge to an outside vertex $x$. Comparison with a PM of $L-x$ gives a simple even alternating path from $z$ to $x$ ending with an $M$ edge. Its suffix after the last old vertex consists of $p\ge1$ new matched pairs. Close this suffix back to the old set by the boundary edge. The result is an odd ear, possibly with equal ends.

**Count the new positions.** If the old set has $a$ pairs and each old vertex can be exposed using at most those $a$ pairs, then entering from either ear end exposes two distinct new vertices at each cost at most $a+i$, $1\le i\le p$. These are the even positions from the two ends. The old paths stay inside the old set. This proves the invariant and the list of bounds $0,1,1,\ldots,m,m$ on the numbers of pairs lost.

**Pass between columns.** In a general graph apply the decomposition above to $M$. There is one unused column. All columns in $D$ are reached from it by alternating assignment paths, using $M$ as assignment. Process them in search order. The root uses the preceding list.

Each new column of size $2p+1$ comes with its own assigned row. If $a$ matched pairs were processed previously, flipping the search path to the new column changes at most these $a$ pairs and the new assignment edge before any internal changes there. Indeed each earlier column on the path can be rematched after deleting its new contact.

Starting at the old contact in the new column gives upper bounds $a+1,a+2,a+2,\ldots,a+p+1,a+p+1$ for its vertices. Charge the unexposable row to the missing second slot at $a+1$. The even remainder contributes no exposable vertices.

**Conclude the count.** Thus at most two slots at every positive cost and one at zero are needed up to $m$. Only slots at least $m-h$ can qualify, giving the claim even when $h\ge m$. Odd cycles attain the bound for $0\le h<m$. Moving the hole either way around the cycle loses one more pair per two edges, realizing each positive cost through $m$ twice.

## 4. Elementary pieces and barriers

### Deletion classes

Call $K$ elementary if it has a PM and its allowed spanning graph $H$ is connected. The graph $K$ can contain additional forbidden edges. Two vertices are in the same deletion class if equal or if deleting both leaves no PM **in $K$**.

**Identify the class.** For a vertex $u$ apply §3 to $K-u$. A PM of $K$ restricts to a maximum matching exposing the mate of $u$. Thus the even remainder has no allowed edges leaving it in $K$, and is empty by connectivity.

The class of $u$ is $A=\{u\}\cup B$, and $K-A$ has $a=\lvert A\rvert$ odd factor-critical components. Any two vertices of $A$ cannot be deleted together by counting the remaining rows. Applying the same argument at each vertex proves transitivity and gives a partition.

**Restrict to one allowed component.** The same proof for a general graph with a PM applies **within a connected component of its allowed graph**. Such a component containing $u$ avoids the even remainder, and the class inside it is the intersection with $\{u\}\cup B$. Adding arbitrary edges inside that row set preserves all PMs, as the odd components still require all rows.

**Project onto columns.** Project the PMs of $K$ to assignments between $A$ and the $a$ components. The projection is connected and every incident row-column pair is allowed. Indeed the projection of the allowed graph is connected with every edge extendible, so every proper nonempty row subset has strict surplus (equality would isolate a balanced block).

Every additional row-column edge then extends by this surplus. Any contact on that edge can be specified by factor-criticality. Edges within $A$ are forbidden. Each odd component has a tight cut, meaning that every PM crosses it exactly once.

### Counting the marked contacts

The next argument bounds a deletion class even when its selected contacts cannot all occur in the same PM.

**Lemma (assignment count).** Let a connected balanced bipartite graph on $2a$ vertices, $a\ge1$, have a perfect matching (PM) and let every edge occur in a PM. Mark some edges so that each PM contains at most one mark. There are sets of high rows and high columns whose sizes sum to $a+1$. Every marked edge joins two high vertices and no edge joins two vertices outside the high sets.

**Proof.** We construct integral row and column potentials for the indicator weights $w$ of the marks. The span estimate will also apply to more than one mark in §10.

**Price the assignments.** Number the vertices so a maximum-weight assignment of weight $s$ is diagonal. Contract these diagonal edges. Each arc $i\to j$ of weight $w_{ij}-w_{jj}$ lies on a directed cycle, so connectedness gives strong connectivity. No cycle has positive weight by optimality.

The maximum weight $p_i$ of a walk starting at $i$, allowing an empty walk, is finite and integral. With $q_j=w_{jj}-p_j$ one has $p_i+q_j\ge w_{ij}$, with sum of all potentials $s$. A simple directed path from any index to any other gives $p_i-p_j\ge-s$. Shift potentials so $\min p=0$.

**Choose the high sets.** If $s=0$ every mark would extend to a positive assignment, so there are no marks. Take all rows and any one column. Otherwise $s=1$ and each normalized $p_i$ is zero or one. If both values occur, the unique marked diagonal index must have $p_i=1$. A path from a zero to a one must use an arc of negative weight entering that index at the first increase.

If all row potentials vanish, shift them all to one and decrease the column potentials by one. Now $p_i\in\{0,1\}$ and $q_j\in\{-1,0\}$. Declare rows with $p_i=1$ and columns with $q_j=0$ high. Their total count is $a+s=a+1$. The inequalities $p_i+q_j\ge w_{ij}$ force both ends of a mark to be high and forbid a low-to-low edge.

**Apply the count to a witness.** Let $W$ be a matching of the elementary graph $K$ leaving two holes $u,v$ and sharing at most one edge with every PM. Write $f$ for its number of edges within a deletion class $A$ of size $a$, $e$ for its holes in $A$ and $p_i$ for the number of its contacts plus holes in component $i$. Each $p_i$ is odd and positive, and

$$
\sum_i p_i=a+2-2(e+f).
$$

Indeed $a-e-2f$ rows send contacts and $2-e$ holes lie in columns. Since the sum is at least $a$, we get $e+f\le1$. Mark the assignment pairs with a selected contact. A PM with two marks could realize the two selected contacts simultaneously, which is impossible.

If $e+f=1$, at least $a-2$ rows and $a-2$ distinct columns are high. Hence $2(a-2)\le a+1$ and **$a\le5$**.

If $e+f=0$, every row is high, so all selected contacts enter one column. Only one $p_i$ can equal three and all others equal one, hence $a\le3$. In particular at most one selected pair can lie inside any deletion class.

### Degree of an exposed vertex

When $A$ contains a hole $u$, one has $e=1,f=0$. The other hole is in one column $Q$. Each other column is a singleton, since fixing its selected contact would allow its whole internal matching to be copied in a PM as well. There are $a-1$ marked distinct rows and columns, so $a\le3$.

For $a=3$ both high sets have size two, and the low row $u$ cannot meet the low column $Q$. For $a=2$ assigning $u$ to $Q$ forces the selected contact in the other column, hence every exit in $Q$ accessible to $u$ must have internal score zero. There are at most two by §3.

For $a=1$ use §3 with $h=1$. Consequently, counting distinct allowed neighbors and with no restriction on order, we have

$$
\deg_H(u),\deg_H(v)\le4.
$$

The argument includes deletions leaving several factor-critical components. The bound is attained on $K_6-uv$ by matching the other four vertices. Each hole sees those four vertices, and a PM cannot copy both selected edges because $uv$ is absent.

## 5. The weighted PM dual

We will use weights to tell when a cut must be crossed exactly once. First we justify the PM polytope, then use its dual to compare the potentials at two vertices that can be deleted together.

### Integrality by contraction

**Describe the polytope.** For a graph with a PM let $\delta S$ be the cut of $S$. The PM polytope consists of $x\ge0$ with vertex sums one and $x(\delta S)\ge1$ for odd $S$. Every PM satisfies these conditions by parity. To prove the converse, take an extreme point $x$ and induct on the order. At order two the edge weights form a simplex, whose vertices choose a single edge. The empty graph has only the empty matching.

**Contract a tight cut.** Suppose a nontrivial odd cut, with at least three vertices on either shore, has sum one at $x$. Contract each shore in turn, discarding loops and keeping parallel edges. Each projected point is feasible because every odd cut lifts to an odd cut. Induction expresses both projections as convex combinations of PMs.

**Choose the same crossing edge.** In either contraction the total probability of choosing crossing edge $e$ is $x_e$. These probabilities sum to one. Select the same crossing edge on both sides with this distribution. Conditional on that choice, sample the two PMs independently from their respective decompositions.

**Splice the PMs.** Retain the original edge identities and keep the common crossing edge once. The splice preserves each internal edge's marginal probability. Its incidence vector therefore has expectation $x$. Since $x$ is extreme, the combination can use only $x$ itself. Thus $x$ is integral.

**Handle strict nontrivial cuts.** Otherwise only nonnegativity and vertex sums can be active. A degree-one support vertex forces an isolated unit edge. Every other connected support component has minimum degree two. More edges than vertices give a nonzero kernel vector of the unsigned incidence matrix. With equal counts the component is a cycle, and an even cycle likewise has an alternating kernel vector.

Small perturbations in both directions along this vector preserve vertex sums, nonnegativity and all finitely many strict inequalities, contrary to extremality. An odd component violates its own cut inequality. Only the isolated unit edges remain, proving integrality.

### Laminarity and slack

For edge weights $w$, ordinary LP duality now gives potentials $y$ unrestricted and $z_S\ge0$ on nontrivial odd cuts, with

$$
\begin{aligned}
d_z(i,j)&=\sum_{S:\,ij\in\delta S}z_S,\\
y_i+y_j&\ge w_{ij}+d_z(i,j),\\
\sum_i y_i-\sum_S z_S&=\tau=\max_{F\text{ a PM}} w(F).
\end{aligned}
$$

Here the cut membership in the distance formula means separation of the two vertices even for a nonedge. Singleton variables, if present, can be absorbed by subtracting their mass from the corresponding $y$. The distance is a nonnegative sum of cut pseudometrics.

**Uncross the shores.** Orient the shores away from a fixed root by taking complements and minimize $\sum z_S \lvert S\rvert(\lvert V\rvert-\lvert S\rvert)$ among optima. A bounded-below linear objective on the nonempty optimal polyhedron attains a minimum.

For crossing shores take the smaller mass off both and add it to the intersection and union if the intersection is odd, otherwise to the two differences. Both new sets are odd. The new sum of cut indicators is componentwise no larger, by checking the four regions. The objective $\tau$ stays fixed, absorbing any singleton cuts as above.

The auxiliary objective strictly drops, by twice the exchanged mass times the product of the sizes of the two differences in the first case, or the intersection and exterior in the second, before any singleton removal. This proves laminarity.

Write $\sigma_{ij}=y_i+y_j-d_z(i,j)-w_{ij}$. Summing over the edges of any PM $F$ gives

$$
\begin{aligned}
\tau-w(F)&=\sum_{e\in F}\sigma_e\\
&\quad+\sum_S z_S\bigl(\lvert F\cap\delta S\rvert-1\bigr).
\end{aligned}
\tag{1}
$$

Both sums are nonnegative. Every optimal PM crosses every positive cut once. With nonnegative weights and $\tau\le1$, any $z_S>1/2$ forces **all** PMs to cross that cut once. A PM crossing more than once crosses at least three times and would contribute more than one to (1). No integrality of the dual is needed.

**Delete two vertices.** Continue with nonnegative weights. If deleting $x,y$ leaves a PM, sum the edge inequalities on that PM. Every odd cut that does not separate $x,y$ must still be crossed at least once, giving

$$
y_x+y_y\le\tau+d_z(x,y).
\tag{2}
$$

If a vertex $b$ has two neighbors $x,y$ deletable together, its two edge inequalities, (2) and the triangle inequality imply $2y_b\ge w_{bx}+w_{by}-\tau$.

## 6. Why a slice has at most twelve vertices

The chain search needs a bound on the number of vertices to pair when there is no further cut along which to divide the graph.

**Slice lemma.** Let $K$ be a finite elementary graph of order $2m$, so it has a perfect matching (PM) and the spanning graph $H$ of edges occurring in PMs is connected. Let $W$ be a matching of size $m-1$ exposing $u,v$. Suppose $W$ shares at most one edge with each PM of $K$. A *split* is a nontrivial odd cut crossed once by every PM and never by $W$. If there is no split, then $m\le6$.

**Proof plan.** A split necessarily separates the holes by parity. We will bound the number of positive cuts separating them. First suppose each hole has two neighbors deletable together. If that argument fails, we contract the exceptional row classes to markers and account for their extra incidences in the dual. Throughout, retain every forbidden witness edge.

### Ordinary holes

Weight every edge of $W$ by one and all others by zero. For $t_S=\lvert W\cap\delta S\rvert$, summing the dual inequalities gives

$$
m-1\le\tau-y_u-y_v+\sum_S z_S(1-t_S).
$$

If each hole has two neighbors deletable together, the first three terms total at most two by §5. Only $t_S=0$ contributes positively. These shores separate the holes, so they form a chain when oriented away from one hole. Reorienting the laminar family preserves this property because the underlying cuts do not cross.

For $m\ge2$, the sizes $3,5,\ldots,2m-3$ allow at most $m-2$ such cuts. Each mass is at most $1/2$ by (1) and absence of a split. Thus $m-1\le2+(m-2)/2$, which even gives $m\le4$. The order-two case is immediate.

### Exceptional row classes

**Classify the columns.** We cannot apply the two-neighbor inequality across an arbitrary barrier. Suppose for a contradiction that $m>6$ and there is no split. For any nonsingleton class $A$ in §4, a column with $p_i=1$ is a singleton. With a selected contact this follows by copying its internal matching. With a hole it follows because otherwise it is a split (the complement contains at least the rows and the other columns).

If $e+f=1$ all columns would be singletons and $m=a\le5$. Otherwise all rows send their selected links to the sole column with $p_i=3$, and every other column is a singleton hole.

There are just two possibilities for a nonsingleton class.

* Two rows have one singleton hole and send both links to the remaining column.
* Three rows have two singleton holes and send all three links to the remaining column.

The singleton holes have all their neighbors in the corresponding class. Each has at least two distinct allowed neighbors since in a connected allowed graph a vertex with a unique neighbor forces an isolated pair. Thus two distinct nonsingleton classes cannot claim the same singleton hole.

All classes just described are disjoint from the holes, so there is one such block or two disjoint two-row blocks. If no nonsingleton class exists, every pair of distinct vertices is deletable and the first argument applies.

**Contract the blocks.** Contract each block of $a$ rows and its $a-1$ singleton holes to a marker. Keep individual exterior edges, removing loops. Every PM uses exactly one link out of each block. Each individual allowed link has a completion inside its block, and every exterior link at the block was allowed by §4. Hence all PMs on the contracted graph lift independently, and every tight cut there lifts to a tight cut.

**Prove bicriticality.** The contracted graph is bicritical (deleting any two distinct vertices leaves a PM). For deleted ordinary vertices use their distinct original classes. For a deleted marker delete instead any one of its rows, which leaves exactly enough rows for the singleton holes, and use the same argument, also for two markers.

For an undeleted block the surviving PM still crosses it once. The contracted allowed graph remains connected. Its order is at least $2m-4$.

**Keep the multiplicities.** Let $L$ be the projected list of $W$ edges, keeping multiplicities. No selected edge was lost. A marker has degree $a$ in $L$. Every ordinary vertex has degree one except for the one remaining hole $v$ in the single two-row case. Give each projected selected edge weight one, even if parallel. PM lifting shows $\tau\le1$.

**Bound the marker potentials.** Apply §5 anew. For a marker link $bx$ in $L$, vertex $x$ has a distinct other neighbor in the allowed graph. Indeed in a bicritical graph of order at least four a vertex with only one neighbor would be isolated on deleting that neighbor and another vertex. The two-neighbor inequality gives $y_x\ge0$, and (2) gives $y_b\le1+d_z(b,x)$. For a remaining hole $v$ we have $y_v\ge-1/2$.

Put $t_S=\lvert L\cap\delta S\rvert$ and let $a_b$ be the selected degree of marker $b$. Summing the inequalities with multiplicities gives

$$
\begin{aligned}
m-1&\le1+\sum_b(a_b-1)y_b\\
&\quad-\sum_{\text{ordinary holes }v}y_v\\
&\quad+\sum_S z_S(1-t_S).
\end{aligned}
\tag{3}
$$

### Charging the marker terms

**Exclude a unique marker crossing.** A positive cut of $t_S=1$ cannot have its unique selected crossing incident to a marker. For a single marker of degree three, take the shore away from it. With a degree-two marker and one ordinary hole, these two exceptional vertices must lie together by parity. With two degree-two markers they likewise lie together. In every case the opposite shore consists entirely of ordinary vertices of selected degree one.

A PM using the marker link exists and is optimal, so crosses that positive cut only once by (1). The whole internal selected matching on the opposite shore can replace the interior, adding at least one more point. The resulting PM would score at least two, a contradiction.

**One three-row marker.** Use $2y_b\le2+2d_z(b,x)$ for one selected link. Cuts have odd $t_S$, and a charged positive cut has $t_S\ge3$. Its negative coefficient in (3) pays both units. This gives $m-1\le3$.

**One two-row marker.** Use $y_b\le1+d_z(b,x)$. Charged positive cuts have $t_S\ge2$. Zero-crossing cuts separate the marker and hole, hence form a chain of length at most $(m-1)-2$. Each has mass at most $1/2$, since a tight one would lift to a split. Thus $m-1\le 5/2+(m-3)/2$.

**Two markers with a selected link.** For two markers joined by a selected link, use (2) directly on the pair. Any cut charged by the distance has even $t_S\ge2$. No cut with $t_S=0$ can separate the markers, as the link crosses every such separation, and parity rules out zero otherwise.

**Two markers without a selected link.** Bound each $y_b$ by one plus the average of its two selected link distances. Charges are at most $t_S/2$ and vanish for positive cuts with $t_S=1$. A zero-crossing cut separates the markers by parity and a tight one would lift to a split. There are at most $m-4$ such positive cuts, each of mass at most $1/2$.

In either two-marker case the resulting bound is $m-1\le3+(m-4)/2$.

All cases contradict $m>6$. This proves the slice lemma even when the witness uses forbidden edges. The [formal proof in §13](#13-lean-4-readiness) sharpens the order bound to 10. The chain search below retains its allowance of 12.

## 7. From splits to a chain

To search without knowing the witness, we need a chain with both small differences and few possible PM crossings.

**Chain lemma.** Let $K$ be a finite simple graph with a perfect matching (PM) and connected spanning graph $H$ of edges in PMs. Suppose a matching $W$ leaves exactly $u,v$ exposed and shares at most one edge with each PM. There is a chain

$$
\varnothing=S_0\subset S_1\subset\cdots\subset S_k=V(K).
$$

Each difference contains at most 12 vertices. Every intermediate shore contains $u$, excludes $v$ and is a nontrivial odd shore. No edge of $W$ crosses it. Exactly one edge of each PM crosses it, and at most 16 edges of $H$ cross it in all.

**Proof.** We contract a split to bound the interface, then recurse to bound the differences.

**Bound one interface.** Contract each side of a split in turn to one exposed marker, using the allowed graph for crossing edges and retaining all internal edges of $K$ on the other shore. Every PM of either contraction lifts to a PM of $K$ by completing the opposite shore at the chosen allowed edge. Conversely every original PM projects. The contracted allowed graph is connected. The internal selected edges give a score-at-most-one near-PM with one original hole and the marker as holes.

Thus §4 bounds the marker's number of distinct neighbors by four on each side, so the original simple allowed graph has **at most 16 crossing edges**. The argument bounds every split of the witness without requiring a bound on all tight cuts.

**Order the pieces.** Recursively split both smaller problems. Any split in a contraction lifts, separating the local holes, and all edges of $W$ remain internal to the resulting pieces. Order first the pieces toward $u$ and then those toward $v$, taking complements in the second chain. Each intermediate shore is a split containing $u$.

The original vertices of each difference belong to one terminal problem, possibly with one or two extra markers there. The slice lemma gives $\lvert S_i\setminus S_{i-1}\rvert\le12$. This covers both a single undivided piece and a sequence of slices.

### Finding candidate shores

**Test simultaneous occurrence.** For two edges $e,f$ of $H$, a PM contains both exactly when they coincide or they are disjoint and deleting their four endpoints leaves a PM. Any edge absent from $H$ returns false. This gives a matching query without listing PMs.

**Propagate the cut constraints.** Grow the two sides from $u,v$. Discard a partial assignment if known crossings exceed 16 edges or four endpoints on either side. Every edge co-occurring with a distinct known crossing must have both ends on one side. Propagate these equalities until stable, rejecting contradictions. Branch on an unassigned neighbor of the assigned set by a fixed deterministic rule.

A complete odd nontrivial shore surviving these tests is tight. Every PM crosses at least once by parity, and no two crossings can occur together. Conversely, propagation preserves every desired shore.

### The dynamic program

We may restrict which edges are selectable for $W$, assign them additive rewards and require a lower bound on the total reward. The PM queries always use the entire allowed graph $H$. Section 8 specifies the selectable edges and rewards.

**Invariant.** On a shore $S$, consider selections covering all required vertices of $S$ internally and scoring at most one against every global PM. Mark a crossing $e\in\delta_H S$ if some PM using $e$ already scores one on the selection. For each set of marks store the greatest reward of a selection realizing it.

**Initialize and extend.** Start with the empty selection, no marks and reward zero. Test every nested predecessor $S\subset T$ with $\lvert T\setminus S\rvert\le12$. Pair the required vertices of $T\setminus S$ using selectable edges, skipping the two holes.

Reject any two distinct local edges that can occur together in a PM. Reject also any co-occurrence of a local edge with an old marked crossing. Otherwise mark exactly the new crossings co-occurring with an old marked crossing or a local edge, including equality. Add the local reward and maximize for each new state.

### Correctness of the transitions

**Splice at a fixed crossing.** Fix an old crossing $e$. Any interior realizing the old score can be spliced to any exterior PM portion at $e$, since exactly that edge crosses. All local edges are outside $S$, and any new boundary edge co-occurring with $e$ either equals it or lies entirely outside $S$.

Thus each rejection and each propagated mark has a simultaneous global realization. Conversely, every offending PM or positive mark restricts to precisely such a transition. These two directions prove that the update preserves the invariant.

**Keep the best reward.** At fixed shore and marks all future feasibility tests agree, and rewards add. Discarding a lower reward cannot lose a better continuation. The terminal shore has no boundary, so its value decides the reward threshold. The chain lemma supplies the needed sequence for any witness. In §8 no feasible reward exceeds the target, which also justifies testing equality.

## 8. From arbitrary graphs to an elementary problem

**Try at most one allowed edge.** First try zero or one allowed edge, filling the remainder by a maximum matching of forbidden edges after deleting the chosen endpoints. Thereafter a valid witness has at least two allowed edges.

**Complete the graph.** Add $d$ independent dummy vertices, each adjacent to all real vertices, obtaining $P$. Its PMs are exactly maximum matchings of the real graph with their holes assigned bijectively to dummies. A witness extends to a near-perfect matching (near-PM) of $P$ covering all dummies, exposing two real vertices. Conversely discard dummy edges. Only real edges are scored. Call the edges of $P$ other than real allowed edges *free* for the local filling tests.

**Identify the active component.** The components of the allowed graph of $P$ factor its PM choices independently, since any internal PMs can be combined. If selected real allowed edges occurred in different components, we could choose a PM containing one in each. Its score would exceed one. Thus all selected real allowed edges belong to a single active component $J$.

The components are the allowed components in $C$ and, if $d>0$, one component comprising $D,B$ and the dummies. This follows from §3. Each dummy can use any vertex of $D$ and each row in $B$ has allowed contacts into $D$. No maximum matching uses any other edge joining these regions. We call the latter component the deficient component. In all cases $\lvert J\rvert\ge4$.

### Localizing the two holes

Replace $J$ by a single vertex $r$ with the union of its external neighbors, obtaining $R$. There is a PM after deleting $r$, so $R$ has deficiency one. Let $D_0$ be the factor-critical component of its exposable set containing $r$, put $U=J\cup(D_0-\{r\})$, and let $O=V(P)\setminus U$.

In $O$ the remaining odd components of §3 are as numerous as the separator rows, and $O$ has a PM, as seen by exposing $r$. All edges from $U$ to $O$ go to those rows.

**Count the crossings.** If $l$ selected edges cross out and there are $o$ actual holes in $O$, the remaining rows must serve every odd column without a hole, so $l\le o$. Also $o+l$ is even and $o\le2$.

The only case besides $o=l$ is $o=2,l=0$, when $U$ is perfectly covered. Combining that interior with a PM on $O$ would copy at least two scored edges, impossible. Thus $l=o\in\{0,1,2\}$ and the interior has exactly two holes when the $l$ contact vertices are counted as holes.

**Test the exterior.** Enumerate these crossing edges among free edges, their $l$ distinct real exterior holes and $2-l$ distinct real interior holes, checking disjointness and a free PM on the remaining exterior.

### Replacing pockets by port pairs

The connected components $Q$ of $D_0-r$ are *pockets*. Each has a PM. Each $Q+r$ is factor-critical by restricting matchings after a deletion, since deleting in $Q$ forces $r$ into it. Its port set $P_Q$ consists of vertices of $J$ adjacent to $Q$ in $P$.

To let an internal pair represent two contacts through a pocket, we must show that adding such pairs preserves every PM used to test the score.

**Pocket lemma.** Let $J$ be a component of the spanning graph of edges belonging to perfect matchings (PMs) of a finite graph $P$ with a PM. Replace $J$ by a vertex $r$ with its outside neighbors. In the resulting graph let $D_0$ be the component containing $r$ in the subgraph induced by vertices exposable in maximum matchings. For each component $Q$ of $D_0-r$, complete its neighbors $P_Q$ in $J$ to a clique in $P[J]$. The resulting graph $K$ has exactly the PMs of $P[J]$. Each $P_Q$ lies in one deletion class of $K$, and every added pair is forbidden.

**Proof.** We first connect the neighbors of $r$ by compatible deletions. We then remove pockets one by one, completing their ports without creating any PM that uses the added edges.

**Connect the neighbors.** Call two neighbors of $r$ in $Q$ compatible if deleting them together leaves a PM of $Q$. Fix a PM of $Q$ and use the ear growth in §3 rooted at $r$. The first odd ear is a circuit through $r$, and its two neighbors are deletable together by matching the intervening vertices and retaining the other pairs.

On a later ear with an end $r$, its new neighbor is compatible with an old neighbor if the other end is an old vertex different from $r$. Follow an old even alternating path from $r$ to that vertex and then the ear back to $r$. Removing the two neighbors on this odd circuit leaves a matching of the rest.

To ensure the other end is old and different from $r$, at each later step choose the boundary edge in the connected graph $Q$, from an old vertex of $Q$ to a new vertex.

Finally an adjacency from $r$ to a vertex already reached is handled by closing its even alternating path with that adjacency. The first neighbor on the path is an earlier ear neighbor, by the construction of the paths. This supplies a connected spanning relation, and each neighbor has a partner.

**Preserve the PMs.** Initially no PM uses a pocket boundary. Indeed a PM restricts to $J$, and in $R-r$ the separator is needed by all remaining odd components, so nothing leaves $D_0-r$.

At a step, temporarily delete $Q$ without adding edges. Each PM of the result extends by the pocket PM. All allowed edges on $J$ persist, with no allowed edge leaving it.

If two compatible pocket neighbors attach to distinct ports $x,y$, those ports cannot be deletable together in the temporary graph, since using both contacts would contradict the induction invariant. Equal ports cause no difficulty. Connectivity just proved and transitivity on $J$ place all ports in a single deletion class, including different ports at the same neighbor by using a partner.

By §4 completing their clique creates no PM using a new edge. This proves the invariant for the next step.

At the end one can restrict to $J$ because the exterior has a PM. Each newly supplied port pair remains forbidden, so its endpoints are still in one class of the final $K$. The allowed graph of $K$ is exactly the original allowed graph on $J$.

### Projecting and lifting a selection

**Project.** In each pocket pair off the selected ports arbitrarily, leaving one unpaired if the pocket has one interior hole. The parity is forced by even pocket size.

A pocket with two holes leaves two ports unpaired if possible. With zero ports in that case, pairing all other contacts would perfectly cover $J$ in $K$, contradicting the two scored edges, as every PM of $K$ extends in $P$.

Together with the holes directly on $J$, the unpaired ports give exactly two exposed vertices on $J$. Each artificial pair is forbidden. Thus the projection is a near-PM of $K$ whose only scored edges are original selected real edges in $J$.

**Lift.** Conversely, specified realizable port patterns and an interior solution lift by replacing artificial pairs, adjoining contacts and filling pockets and exterior. Independence of PM choices on the original allowed components ensures the same global score test.

### Ordinary components and rewards

**List the patterns.** Suppose $J\subseteq C$, so all its vertices are real. By the pocket lemma and the deletion-class count of §4, every port set has size at most **five**. This bounds available vertices. A pocket without holes uses at most two contacts. The [examples in §11](#11-counterexamples-and-the-next-slack) show why limiting the available set to three would lose witnesses.

For each pocket compute its list of feasible selected port subsets of the correct parity, by trying distinct free contacts at those ports and testing a free PM on the remaining pocket after removing holes and contact vertices.

**Fix the special pockets.** At most two pockets have holes. Guess their listed patterns, reject overlaps and choose the two exposed vertices as above. Any extra contacts in each such special pocket must form at most one pair by §4. Force this pair by deleting other selectable edges at its endpoints.

A pattern of five contacts leaving only one exposed port would require two such pairs and is impossible. If two special pockets each have a hole they must each leave one port, by parity.

**Identify obligatory pockets.** Every remaining pocket uses either zero or two ports. A pocket without an empty option is obligatory. Two obligatory pockets in one class would require two internal pairs there, impossible even if the port sets are disjoint. Compare class representatives by two-vertex deletion in $K$.

**Assign the rewards.** Give each pair realizable in an obligatory pocket reward one, all other selectable pairs reward zero. The initial selectable edges are those of $P[J]$, augmented by realizable pairs. A forced pair for a special pocket has reward zero and its endpoints cannot be used elsewhere.

**Prove sufficiency.** Each reward-one pair identifies its unique obligatory pocket. In a complete selection at most one pair per class is used, so reward at least the number of obligatory pockets is necessary and sufficient. In particular an optional pocket cannot be used twice. If the same edge has multiple possible realizations, use its obligatory realization first. This proves both directions of the pattern and reward tests.

For large $J$ the degree filters of §4 apply to the two exposed vertices of this projection. Run §7 for each pattern. Components with no valid pattern are discarded.

## 9. Bounding the deficient component

### Rows and columns

Here $d>0$. In this section $b$ counts separator vertices. In the completion the rows $A$ are the $b=\lvert B\rvert$ original separator vertices and the $d$ dummies. The $k=b+d$ columns are the factor-critical components of $D$. All exterior contacts of $J$ are on rows, so the projection can only add row-row edges. Writing $e$ for row holes, $f$ for selected row pairs and $p_i$ for contacts plus holes in column $i$, the odd-component count of §4 gives $e+f\le1$, with all $p_i=1$ or one $p_i=3$. This step does **not** require the ordinary five-port bound.

The connected covered assignment graph of these rows and columns has at most one selected *real* contact in each assignment, by realizability. If $e+f=1$, at least $b-2$ real rows and as many distinct columns have selected real contacts. Otherwise all $b$ real rows and at least $b-2$ columns do. Thus

$$
2(b-2)\le b+d+1,\qquad b\le d+5.
$$

For any column $Q$, a dummy can be assigned there at any chosen vertex, so every near-PM of $Q$ has overlap at most one with the internal selected edges. If $p_i=1$, these edges themselves form a near-PM and $\lvert Q\rvert\le3$.

### A first cutoff from the cone

**Add an unpaid edge.** For $p_i=3$ the internal selection leaves three vertices uncovered. Adjoin a universal apex $a$ and join it in the selection to one of the three by an unpaid edge.

This cone of order $2m=\lvert Q\rvert+1$ is bicritical. Deleting the apex and another vertex uses factor-criticality. After deleting two ordinary vertices, start with a PM missing the first and reassign the mate of the second to the apex. Every edge is allowed by bicriticality.

The near-PM now has $m-2$ paid edges, score at most one.

**Bound a split shore.** For a split, the shore away from the apex contains one hole and is otherwise internally covered by paid edges. Use a PM joining the apex to that hole. Tightness permits copying all internal selected edges there, so the shore has size at most three.

**Contract once.** If a split exists, contract that three-vertex shore. The resulting graph is still a cone over a factor-critical graph, because each edge from the universal apex is still allowed. Its projected near-PM retains the unpaid edge and has one fewer paid edge. A further split would lift to an original split of shore size at least five, since the new hole is the contracted shore. This is impossible.

In the resulting split-free cone of order $2m'$ the first inequality of §6 now reads $m'-2\le2+(m'-2)/2$ using the two-neighbor bound, with small orders immediate. Hence $m'\le6$, $m\le7$ and $\lvert Q\rvert\le13$. In particular the looser cutoff of **23** is safe. The direct order-25 synthesis limit in §12 has no bearing on this proof.

### The sharp nine-vertex bound

The following argument counts the selected pairs directly, without using the dual or a search cutoff.

**Proposition (three uncovered vertices).** Let $Q$ be a finite factor-critical graph and $L$ a matching leaving exactly three vertices $T$ uncovered. Suppose every matching covering all but one vertex of $Q$ shares at most one edge with $L$. Then $w=\lvert L\rvert\le3$ and $\lvert Q\rvert=2w+3\le9$. Both bounds are attained.

**Proof.** We associate each selected pair with a subset of the three uncovered vertices whose neighborhood is as small as factor-criticality permits.

**Establish surplus.** If $w\le1$ there is nothing to prove. Suppose $w\ge2$. The set $T$ is independent since a single edge in it would complete $L$ to a near-PM. For every nonempty $S\subseteq T$, factor-criticality gives

$$
\lvert N_Q(S)\rvert\ge\lvert S\rvert+1.
$$

Indeed each vertex has neighbors, and deleting one of the neighbors still leaves a matching saturating $S$.

**Locate a tight set for each pair.** Fix $ab\in L$ and consider $Q-a-b$. It has deficiency one by removing the edge at $b$ from a PM of $Q-a$.

Every exposable vertex there belongs to $T$. Otherwise, if $x$ is exposable and $xy\in L-\{ab\}$, in a near-PM missing $x$ replace the edge at $y$ by $xy$. Adding $ab$ now gives a near-PM of $Q$ scoring at least two.

Thus the nonempty exposed set $S$ is independent. By §3 it has exactly $\lvert S\rvert-1$ external neighbors in $Q-a-b$. The preceding surplus inequality forces $\lvert N_Q(S)\rvert=\lvert S\rvert+1$ and **both** $a,b\in N_Q(S)$.

**Count disjoint pairs.** Call such an equality set tight for this paragraph. Intersecting tight subsets of $T$ have tight union, since neighborhood cardinality is submodular and the lower bound applies to their nonempty intersection and union. The inclusion-maximal tight subsets are therefore disjoint.

Every edge of $L$ has both endpoints in the neighborhood of at least one such maximal set. A set of size $s$ can account for at most $\lfloor(s+1)/2\rfloor\le s$ disjoint edges. Summation gives $w\le \lvert T\rvert=3$, hence **$\lvert Q\rvert\le9$**.

**Attain equality.** In a clique on six vertices take three disjoint pairs and give each pair its own degree-two terminal adjacent to both endpoints. After any deletion, match each surviving terminal to a surviving neighbor and pair the even remainder in the clique. At least two terminals must be matched in any near-PM, blocking at least two selected pairs. Deleting one terminal allows its pair to be selected.

### Searching the bounded region

**Size.** After capping, the coarse deficiency bound $d\le96$ gives $b\le101$ and $k\le197$. Even using 23 vertices per column, the real region has at most $101+23\cdot197=4632$ vertices. Thus **4,632** bounds the order of $B\cup D$. The bound **64** in the formal decision applies to the capped deficiency.

**Search.** Enumerate disjoint subsets of the region's allowed real edges. Prune any pair that can occur together in a maximum matching of the **whole reduced graph**. For each surviving subset, test whether a matching of forbidden edges on the unused vertices can supply the remaining edges needed for size $n-1$. Trim any excess.

The subset size has an absolute bound. This handles the deficient case without guessing dummy assignments or enumerating PMs. Skip this branch if $D$ is empty or its necessary bounds fail. The ordinary components must still be tested.

## 10. Complexity, correctness and other regimes

### Correctness of the full decision

For $n=2$ take the empty matching. For $n\ge3$, §2 reduces a strict drop to a size-$n-1$ witness and proves that no smaller size qualifies. The zero- and one-allowed-edge trials test exactly their respective choices by forbidden matching. With at least two allowed edges, §8 confines them to one active component.

If it is deficient, §9 enumerates the necessary choices and verifies each by a global pair and filling test. Otherwise §8 projects the witness to an ordinary component. The chain of §7 and the rewards realize the projection. Conversely, an accepted projection lifts through the pockets and exterior to a witness. Thus a successful trial gives value $n-1$ and failure of all trials gives $n$. Comparing the value with the supplied budget completes the decision.

### Operation count

Vertex labels may first be replaced by $0,\ldots,N-1$. All matching queries in the polynomial distance-two procedure are cardinality tests. The dual is a structural certificate used in the proof.

**Preprocessing and the deficient region.** We count unit-cost word operations using adjacency tables or indexed sets and cubic-time matching. Put $M=N+1$. Completion has fewer than $2M$ vertices. We allow $O(M^2)$ for set and graph operations on whole graphs. Preprocessing takes $O(M^5)$ time. The bounded-region branch costs $O(2^{\binom{4632}{2}}M^5)$ including its cached pair tests.

**Ordinary components.** Per ordinary component there are $O(M^6)$ boundary choices, since $l$ crossing edges cost $O(M^{2l})$ and the actual holes $O(M^2)$.

There are at most five ports per pocket, so listing contact realizations and testing the residual matching over all pockets costs $O(M^{10})$ per choice (even trying $O(M^5)$ tuples per pocket suffices). Class tests are cheaper. The special patterns and hole choices within those patterns contribute a constant.

**Count candidate shores.** For one DP call the cut search has depth at most $2M$. At every binary decision use the fixed assigned neighbor to encode the choice as same or opposite. Every opposite decision consumes a distinct crossing edge. There are $O(M^{16})$ complete shores, since the deterministic search is encoded by the at most 16 positions of opposite choices, with trailing same choices implicit. There are $O(M^{17})$ prefixes, including failed children of feasible prefixes.

**Cache simultaneous occurrences.** At most $O(M^4)$ co-occurrence queries on one $H$ need matching calls, costing $O(M^7)$. With caching even $O(M^6)$ work per search node suffices for all repeated propagations.

**Count transitions.** There are $O(M^{32})$ ordered shore pairs, at most $2^{16}$ states per shore and at most $11!!$ local pairings. The local recursion sees at most twelve vertices regardless of input order. Allowing $O(M^2)$ per pair besides constant state factors gives $O(M^{34})$ per DP call.

**Combine the costs.** Multiplying by $O(M^6)$ and $O(M)$ components leaves slack in $O(M^{42})$. This bound uses ordinary indexed storage for graph and memoization operations. Sorted arrays or balanced trees in place of hash tables fit the extra factor. Bit costs of labels and counters are logarithmic.

No polynomial claim is made for the independent SAT, synthesis or reference scripts.

The resulting $O((N+1)^{42})$ bound is a worst-case complexity estimate. The large constants limit its practical use.

### Bipartite graphs for arbitrary fixed slack

**Complete the two sides.** Add opposite-side dummy rows and columns to absorb the numbers of unmatched original vertices on the two sides, joining dummies only to originals. A PM restricts to a maximum matching and a witness extends leaving one real hole on each side.

Each connected allowed component is balanced and covered. All internal edges are allowed by strict surplus, and cross-component edges directed from row component to column component form a DAG. A directed cycle would permit using those edges and completing within each component after deleting one prescribed row and column, making the cross edges allowed.

**Follow the flow.** In the extended witness the cross edges have flow imbalance only at the two hole components. A unit flow on a DAG is one path, or empty when the holes are together, by removing a source-to-sink path and observing no nonempty circulation remains. Hence each component has a full assignment or one missing row and column internally.

**Count the paid edges.** Weight selected real internal edges one. The local optimum scores $s_i$ sum to at most $h$ by independence. By the assignment potentials of §4 a local partial assignment earns at most $s_i-p_x-q_y\le2s_i$ when missing row $x$ and column $y$ (use $q_y=w_{yy}-p_y$ and the span bound).

Full assignments earn at most $s_i$. Thus at most $2h$ allowed real edges are selected globally.

**Decide the instance.** Enumerate them, check their score by weighted matching and fill by forbidden edges. This is polynomial for fixed $c$, and §2 handles small $n$.

The [bipartite parameterized algorithm](../top_end/report.md#32-a-bound-on-the-flexible-part-with-unbounded-deficiency) also removes $c$ from the polynomial exponent.

### Unbounded covered planar examples

For $t\ge3$, the graph constructed by `flexible(t)` in [examples.py](examples.py) has the path $a_1,b_1,\ldots,a_t,b_t$, edges $a_i a_{i+2}$ for $1\le i\le t-2$, $b_i a_{i+2}$ for $2\le i\le t-2$, and $xy,xb_t,yb_{t-1},ya_{t-1}$.

**Draw the graph.** Draw the path along a line. The intervals $[a_i,a_{i+2}]$ go on alternating pages by parity of $i$, with $[b_i,a_{i+2}]$ nested on the same page. At the right, put the path $a_{t-1},y,x,b_t$ and the chord $yb_{t-1}$ on the page opposite $[a_{t-2},a_t]$, outside the intervals ending at $a_{t-1}$. A triangle at $y$ gives nonbipartiteness.

**Select the witness.** The witness consists of $b_i a_{i+1}$ for $i<t$ and $xy$.

**List the PMs.** If $xy$ is used, $b_t$ forces $a_t$ and induction backwards forces the path diagonal. Otherwise $xb_t$ is forced. If $ya_{t-1}$ is used, $b_{t-1}a_t$ and the earlier diagonals are forced.

If $yb_{t-1}$ is used, counting the remaining $a$ and $b$ vertices forces exactly one edge $a_i a_{i+2}$. All earlier diagonals are forced from the left, then $b_i a_{i+1}$ is forced since $a_{i+1}$ has no other available partner, and the remaining $b_j$ take $a_{j+2}$ for $i<j\le t-2$ in order.

This gives exactly $t$ PMs. Each takes one witness edge and their union is the graph. Thus the covered planar orders are unbounded. For larger fixed $c$ the same witnesses still qualify whenever $n\ge c$.

## 11. Counterexamples and the next slack

### Why three ports do not suffice

**Counterexample (four and five ports).** For each $k\in\{4,5\}$ there is a graph on $2k+2$ vertices with a perfect matching, a size-$k$ matching of maximum overlap one with perfect matchings, and a unique possible active component whose pocket has $k$ ports. Thus a cutoff of three rejects positive instances, and the bound of five in §8 is attained.

**Build the core and pocket.** For $k=4,5$ use rows $0,\ldots,k-1$ and columns $k,\ldots,2k-1$. Start with the complete bipartite graph and omit all pairs from rows $3,\ldots,k-1$ to columns $2k-2,2k-1$. Add the edge $(2k,2k+1)$ and both contacts from each row to its ends.

**Identify the allowed edges.** The pocket edge is forced in every PM since the columns need all rows. In the balanced core the last two columns take two of the first three rows. Every core edge extends by this description. The contacts from the rows to the pocket are all forbidden.

**Exhibit the witness.** The witness uses $(i,k+i)$ for $0\le i<k-2$ and $(k-2,2k),(k-1,2k+1)$. It has size $k$ and score one because only one of the first three rows can take an earlier column. The first $k-2$ selected edges use distinct rows among the first three and earlier columns. Each can occur in a PM, so the score is exactly one.

**Force the active component.** A size-$k$ matching can take at most two forbidden contacts, since there are only two pocket vertices. It must select at least two allowed edges, which must lie in one component. Only the core can supply them. All $k$ rows are ports, although the displayed witness uses just two contacts. Four or five available ports do not permit four selected contacts in an ordinary pocket.

### A residual tie is unsafe

**Counterexample.** Two matchings can tie in the residual problem, even in the number of globally allowed edges selected there, and give different scores when the same edge is restored.

Use the path $0,1,\ldots,7$ and edges $13,24,26,38,59,79,89,36,78$ (digits denote endpoints). Condition on $89$. Removing 8 and 9 leaves a unique PM $01,23,45,67$. Both $12,34,56$ and $13,24,56$ avoid that PM and leave 0 and 7 exposed. Even the number of globally allowed selected residual edges is tied at two.

**Restore the edge.** Restoring $89$ gives scores one and two respectively. Indeed a global PM using $24,56$ is $01,24,38,56,79$.

The first candidate cannot share two edges, since $12$ is forbidden, $89$ forces the residual diagonal and $34,56$ together leave 7 with no possible mate after $01$ unless 7 takes 8 or 9, stranding the other.

Thus the costs are four and three. This is why the chain remembers conditional scores at each crossing.

### Bricks at distance two and three

**Bricks and $c=3$.** A brick is a nonbipartite matching-covered graph without a nontrivial tight cut, equivalently a 3-connected bicritical graph (standard brick characterization, see [literature.md](literature.md)). For $c=2$ the original slice lemma rules out order greater than 12. In a brick both holes have two neighbors deletable together and there is no split. The ordinary-hole estimate in §6 gives $m\le4$, hence order at most **8**, as does the formal theorem in §13. The [archived finite searches](#brick-and-coupling-searches) give a positive example of order eight and independent evidence at orders 10 and 12.

For $c=3$, (1) permits a triple crossing on a cut of mass **one** at score zero. Only mass strictly above one forces tightness uniformly. Even with deletable neighbors at both holes the estimate becomes $m-1\le4+(m-2)$, so it imposes no size bound. At general $h$ the threshold is $h/2$ and the same obstruction persists.

The saved degree-at-most-four bricks of orders 12, 14 and 16 have optimal near-PM score exactly two. The last two orders exceed the $c=2$ bound. These finite examples alone do not establish unboundedness. The [later strip construction](../top_end_c3/report.md#9-brick-anatomy-and-an-infinite-construction) proves it.

### What independent brick choices can rule out

The coupling experiment in §12 tests a proposed construction from two of the saved bricks. It uses the following counting obstruction. Join two copies by disjoint links. A size-one-below-maximum witness using $q$ links leaves local deficits summing to $q+1$, measured in edges relative to the two local PM sizes.

A deficit of zero fails immediately because a product PM can copy that entire side. For $q\le4$ and both deficits positive, one is at most two and the other at most four. The [recorded local minima](#brick-and-coupling-searches) then imply that independent product PMs score at least three. This argument depends on those finite minima. A construction changing the interiors or eliminating product PMs would require another argument.

## 12. Verification record and reproduction

### Interface and implementation history

For a NetworkX graph with nonnegative integer labels, [poly.py](poly.py) uses polynomially many ordinary matching queries and bounded local choices. Use `poly.decide(g, b)` for the budget, `poly.beta2(g)` for the minimum size and `poly.poly(g)` for the raw drop predicate. The first two reject a negative radius. The raw predicate also has boundary cases used in the tests. The routine `cap_twins(G,h)` caps the low-degree classes of §2. At distance two this implementation uses 96 for deficiency and 23 for column order.

The archived [two.py](two.py) used the false three-port cutoff and rejects both constructions in §11. The [corrected enumerative reference](two_fixed.py), `two_fixed.py`, allows five. Neither enumerator decides instances for the polynomial solver. The [verification summary](check.log) records the comparisons.

### Reproducing the runs

All paths here are relative to this directory. Existing baseline scripts and outputs were retained. The original baseline used Python 3.12.13. For the new runs Python 3.12.14, NetworkX 3.7 and python-sat 1.9.dev27 were used. The inherited [structure.py](structure.py) locates the preinstalled packages on its import path. No installation is needed in the original environment.

Use Python's no-bytecode option. The commands below write their own logs. On the original Windows installation the Python 3.12 executable is under the user's Codex primary runtime in the `dependencies/python` directory. A different default Python may not load the CPython 3.12 SAT binaries.

~~~text
python -B run_sat.py
python -B crosscheck.py two
python -B crosscheck.py poly
python -B stress.py
python -B large.py
python -B audit.py
python -B cone.py
python -B couple.py
python -B check_logs.py
~~~

### Regression examples

The saved zero-based probe labels 46, 47 and 48 repeat one further false negative. Its upper-triangular adjacency lists (unlisted lists empty) and a witness are

~~~text
0   1 8 12
1   2 7 10 12 14 15
2   3 8 10 14
3   4 5 7 10 12
4   5 6 12
5   6 8 12 14
6   7 14 15
7   8
8   9
9   10 14
10  11
11  12
12  13
14  15
W   (0,12) (1,15) (2,14) (3,5) (4,6) (7,8) (9,10)
~~~

There are seven PMs. The witness has score one. Exact lists for all failures appear in [audit.log](audit.log). The two stress failures of the original implementation repeat the first two constructions.

### Brick and coupling searches

**Brick search at distance two.** The archived search excluded orders 10 and 12 and found a positive graph of order eight. For exhaustiveness on these orders a successful near-PM in a brick must have maximum overlap exactly one, since every edge is allowed. Augmenting it along a shortest path gives a diagonal PM, with one common edge and a single alternating path on all remaining vertices. Relabeling yields exactly the fixed pair in [brick.py](brick.py).

The encoding demands a PM after every two-vertex deletion and minimum degree three. A violating PM excludes only graphs containing all its edges. A failing connectivity cut requires a new edge across the exhibited separation. Thus an exhausted search rules out that order, subject to trusting the solver and program. No independently certified UNSAT proof files are claimed.

**Local minima at distance three.** For the three saved $c=3$ bricks in increasing order, exhaustive local minimization of maximum PM overlap at deficits $1,2,3,4$ gives respectively $(2,2,1,1),(2,2,2,1),(2,2,2,1)$.

Join two disjoint copies by $r$ vertex-disjoint links between equally numbered initial vertices. Both unrestricted solvers reject all six unordered pairs with repetition at $r=1,2,3,4,6,8$. The PMs using no links already suffice in 35 cases.

**The exceptional product test.** The exception to the product obstruction joins the two order-12 copies with eight links. The witness using seven links (indices $0,2,3,4,5,6,7$) and $(1,9),(10,11)$ in each copy scores at most two against the product family.

Replace its link $(7,19)$ by $(7,8)$ and $(19,20)$ to obtain a global PM overlapping it in **ten** edges. Both solvers needed one further separation round on this graph. The exact selected and separating edge lists are in [couple.log](couple.log).

This obstructs the proposed independent-brick construction. A more general reduction could change the interior or eliminate product PMs. No hardness or general polynomial-time conclusion for $c\ge3$ follows from this probe.

### Baselines and independent comparisons

**Baseline.** [verify.log](verify.log) is the pre-existing baseline of 1,253 atlas graphs, 57,978 matchings, 3,528 checks, 1,868 rooted checks, 50 extras and 57,580 exposure tests. [probe.log](probe.log), [timing.log](timing.log) and [brick.log](brick.log) were read without regeneration. The two order-18 brick limits remain inconclusive.

**Unrestricted SAT tests.** [run_sat.py](run_sat.py) executes the original `sat.run` driver. The bare driver was interrupted during expensive structural comparisons. The wrapper leaves graph generation, both CNFs, their models and all assertion comparisons in place. It augments only the independent negative prefilter.

If deleting one center leaves $q$ triangles each adjacent to it, a size-$q$ matching uses at least $q-1$ internal edges. A maximum matching can copy at least $q-1$ by attaching at an unused triangle or sacrificing just one when all are used.

On small deficient inputs the second filter searches matchings with bit sets of maximum matchings sharing at least $j$ chosen edges. Adding $e$ updates level $j$ by union with the previous level intersected with the mask of $e$. Attaining level $c$ is irreversible. This is exact independent backtracking.

Thus the logged “mean” bucket includes these extra negative tests. [sat.log](sat.log) records **182 graphs, 531 tests per engine, 220 positive and 311 negative**. All edge and hole choices are unrestricted. CaDiCaL 1.9.5 and Glucose 4 agree.

**Cross-checks.** [two.log](two.log) and [poly.log](poly.log) cover all atlas graphs (1,028 positives for the raw score-one test, including boundary cases), the same 50 extras with explicit path oracle, all 182 SAT graphs including the 45 saved probe entries, all four positive brick records and three port sizes.

The path oracle checks the full value as well for $n\ge2$. The original discrepancies are recorded as expected regressions. Both corrected solvers agree with the independent decisions.

**Stress cases.** [stress.log](stress.log) contains 98 cases, 17 positive, including two-port path pockets on flexible cores, stars creating real deficiency and exterior contacts, endpoint deletions with multiple odd components, additional forbidden edges, paired obligatory pockets, deterministic mutations, odd components across the size cutoff, separator-size tests and deficiency 104 after capping.

There are nine positive chain traversals. The enumerative implementations run on 95 cases.

The remaining complete graphs of orders 20, 32 and 42 omit the reference enumerators. Their PM counts are $(N-1)!!$. For cliques and star forests all disjoint pairs extend, so an at-most-one constraint is exact alongside the vertex equations.

**Larger graphs.** [large.log](large.log) adds eight noncomplete cases of orders 20 through 60. A two-row ladder with $r$ rungs has $F_{r+1}$ PMs by taking either the first rung or two horizontal edges. A single bridge to $K_{10}$ is forbidden by parity and multiplies the count by 945, reaching 114,716,385.

**Separation oracle.** The large and stress SAT tests start with all edge variables and the exact number of holes. Each offending maximum matching found by weighted matching adds valid pair exclusions. Each iteration removes the current model. UNSAT is conclusive for the whole problem since the constraints are necessary, and success is checked by a global optimum. This separation is only a test oracle.

### Graph synthesis and its limits

**Degree and split searches.** [audit.log](audit.log) separates graph synthesis from projected-count tests. At orders 14 and 16 the synthesis fixes a diagonal and a shortest-path witness with zero or one common edge, the two possible normal forms by §2. For a degree violation five PMs must use distinct neighbors at the first hole. For no split every nontrivial closed shore must have a PM crossing at least three times. Missing connectivity requires a PM crossing the currently disconnected allowed components. All eight searches exhaust.

**Initial cone search.** An independent cone search on 13 real vertices exhausted its search space. The unstrengthened search on **25 real vertices reached LIMIT after 200 refinements**. That run is inconclusive.

**Projected counts.** The separate count CNFs test the derived inequalities for a 25-vertex column, port counts, two required pairs in one class, row sizes and twin capacity. They do not independently prove the hypotheses of the inequalities. See §§2–9 for the proofs.

**Strengthened cone search.** [cone.log](cone.log) records the strengthened synthesis after the sharper proof. Both engines use graph-edge variables, explicit matchings after each vertex deletion and the exposed-set consequence of §9 for each selected pair. Remaining overlap violations are separated by weighted matching.

They find order-nine equality cases and certify UNSAT at real orders 11, 13, 15, 25 and 27. This settles the bounded test at 25 with the extra necessary constraints. The earlier unstrengthened run remains recorded as limited. The analytic proof of §9 is independent of both searches.

**Log checks.** [couple.log](couple.log) records restoration, the local minima and all 36 coupled graphs. [check_logs.py](check_logs.py) checks expected cases, comparisons, regression sets, model data and explicit limits. Success establishes consistency of the recorded outcomes. The script does not verify proof traces. [literature.md](literature.md) describes the source and search limitations.

## 13. Lean 4 readiness

### Completed formalization

The [Lean 4 companion](lean/README.md) contains **486 theorems** in 44 proof modules. The generated query module brings the inventory to 45 files. The [declaration index](lean/INDEX.md) and the saved [audit](lean/audit.log) and [replay](lean/replay.log) document the checks. The formal results concern finite combinatorial predicates. The Python implementation, word-operation count and separate bipartite and planar discussions are outside this formalization.

**Decision equivalence.** Let $G$ be a finite simple edge set with every endpoint in the finite set $X$, including isolated vertices in $X$. Let $n=\nu(G)\ge2$ and let $b$ be a natural budget. Take any $K$ satisfying `Capped G X K 1`, which keeps the prescribed number of representatives of each neighborhood. Such a $K$ exists by `capExists`. Write $H$ for `TopEnd.trim G X K`.

[`General.betaViaBounded`](lean/BoundedDecision.lean#L204) proves $\beta_{n-2}(G)\le b$ exactly when at least one of the following holds. Lean uses natural subtraction.

* The matching number is $n=2$.
* The budget satisfies $n\le b$.
* The budget satisfies $n-1\le b$, the capped deficiency satisfies $\lvert K\rvert-2n\le64$, and `BoundedRegions H K` holds.

The [bounded test](lean/BoundedDecision.lean#L182) tries the empty allowed set, one allowed edge, a deficient trial or an ordinary component of the even remainder. The [capacity proof](lean/TwinsDeficiency.lean#L584) gives both **64** and the coarse **96**. The [deficient search](lean/DeficientSearch.lean#L138) retains the conservative **4,632-vertex** region bound and tests co-occurrence and forbidden completion on the whole trimmed graph.

**Dual certificates.** In the following results the graph is simple with all endpoints in $X$. For even $\lvert X\rvert$ and a root $x\in X$, [`General.edmondsIntegral`](lean/Edmonds.lean#L122) supplies, for every feasible rational fractional point and rational objective, a PM attaining at least that value. A PM need not be supplied in advance. The formal proof compares objectives on contracted simple graphs. Section 5 couples convex decompositions while retaining parallel identities.

Given a PM, a root in $X$ and `ScoreOne G X M`, [`General.optimalLaminar`](lean/Certificates.lean#L26) produces a PM and a reduced laminar dual for the indicator of $M$. Their common optimum is at most one. The score hypothesis says that two distinct selected edges cannot occur together in a PM.

**Slice bounds.** Let $x,y$ be distinct vertices of $X$ and let $M$ be a PM after deleting them. Assume `ScoreOne G X M` and no split. With a PM on $X$ and bicriticality, [`General.bicriticalEight`](lean/Edmonds.lean#L163) gives order at most **8**. Under elementarity, [`General.sharpSlice`](lean/SharpSlice.lean#L312) gives order at most **10**. It charges the original dual directly. The [layout proof](lean/LayoutExistence.lean) supplies differences of at most ten, while the recurrence permits **12**. Each split has at most [16 allowed crossing edges](lean/Ports.lean#L139).

**Components.** For an elementary graph with a two-hole matching of score at most one, [the class bound](lean/PortBounds.lean#L175) gives at most **five ports** per pocket. For a global witness one short of maximum with score at most one, [the column bound](lean/DeficientColumns.lean#L102) gives at most **nine vertices** per exposable factor-critical component. The final decision works directly on real vertices. It needs no extra vertex labels for dummies and no supplied layout or dual.

### Historical dependency plan

The original report proposed the following order. It records the intended proof obligations, including the operation count that remains external. The completed development above sometimes uses different arguments.

1. Define finite matchings, simple alternating paths, new-edge cost and symmetric difference. Prove component alternation, size balance, charging, shortest-flip monotonicity, near-maximum overlap equality and the budget reduction.

2. Formalize relabeling independent twins, preservation of path length and matching number, small-cover kernel, endpoint-neighborhood count and deficiency cap.

3. Establish Hall by alternating reachability, the deficiency formula by the maximal-barrier induction, Gallai–Edmonds reachability and forced/avoided assignment edges. Prove the alternating ear growth and exposure-slot bounds.

4. Prove PM component products, deletion-class transitivity via the graph minus a vertex, clique saturation, strict surplus and assignment potentials via cycle cancellation. Derive the row parity identity, five-port, one-pair and degree-four lemmas.

5. Formalize odd-cut polytope integrality by contraction and coupling, finite LP duality or a verified specialized dual certificate theorem, laminar uncrossing, the slack identity, deletion metric bound and two-neighbor bound.

6. Define closed tight splits. Prove the ordinary-hole estimate, exceptional row-block classification, simultaneous marker contraction and bicriticality, marker charges and the twelve-vertex lemma. Then prove lift, interface bound and chain induction.

7. Prove pair co-extension by residual PM testing, cut search completeness and bounded branching. State the DP invariant as existence of a maximum-reward prefix for each conditional score subset. Prove the crossing splice, transition equivalence and terminal criterion.

8. Prove dummy completion and score preservation, exterior row balance, pocket compatibility connectivity, simultaneous clique replacement by induction, projection and realization, special pattern parity and compulsory pair rewards.

9. Prove the deficient assignment bound, the unpaid-apex cone lemma, and the sharper independent-terminal bound by submodularity. Finish with bounded allowed-subset search, the component case split, global decision equivalence and the operation count. Keep matching-oracle correctness and the LP existence theorem explicit dependencies until independently discharged.

The largest dependencies in that plan were the finite polyhedral argument, marker contractions with edge identities and lifting several pockets simultaneously. The regression examples supply no axioms to the proofs.
