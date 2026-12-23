# The top end on general graphs

## Foreword

Can a matching smaller than maximum force every augmentation to use almost as many new edges as a maximum matching has edges? One edge short of maximum, a long shortest augmentation means small overlap with **every** maximum matching. For fixed slack, we can decide the question in polynomial time by searching for a matching whose overlap stays below a fixed bound.

Let $G$ be a finite simple undirected graph on $N$ vertices, with maximum matching size $n=\nu(G)$ and deficiency $d=N-2n$. Fix an integer slack $1\le c\le n$ and set the radius $r=n-c$ and overlap budget $h=c-1$. Call an uncovered vertex a *hole*. An augmenting path joins two holes and alternates between new and matched edges. With $j$ new edges it has $2j-1$ edges in all. Write $\ell(M)$ for the least such $j$ on a simple augmenting path for $M$, with value $+\infty$ if $M$ is maximum. Over all matchings $M$ in $G$, we seek the minimum

$$
\beta_r=\min\{\lvert M\rvert\mid\ell(M)>r\}.
$$

The **strict drop** decision asks whether $\beta_r<n$. The **full budget** decision takes an additional nonnegative integer $b$ and asks whether $\beta_r\le b$. A maximum matching always meets the path restriction.

**Example.** On the path $1,2,3,4$, let $W$ consist of the middle edge. Replacing it by both end edges costs two, so $\ell(W)=2$. The unique maximum matching avoids $W$. With $n=2$ and $c=1$, the radius is one and $W$ witnesses a strict drop. The empty matching costs one to augment, so $\beta_1=1$. The full answer is negative for $b=0$ and positive for $b=1$.

Add the edge joining vertices 1 and 4. They are free in $W$, so the cost falls to one. A maximum matching now contains $W$, although the original maximum matching still avoids it. A test against the original matching alone would accept a false witness.

## 1. Result

**Theorem (fixed slack).** Fix an integer $c\ge1$. Given a finite simple graph $G$ with $n=\nu(G)\ge c$ and arbitrary deficiency, let $\beta_{n-c}$ be the minimum size of a matching for which every simple augmenting path uses more than $n-c$ new edges. There is a deterministic polynomial-time test for $\beta_{n-c}<n$ and another for $\beta_{n-c}\le b$ given a nonnegative integer budget $b$. The exponent depends on $c$. This gives an XP bound in $c$. Fixed-parameter tractability on general graphs remains open here.

### Proof overview

**Reduce the size.** Shortest augmentations preserve the path restriction. A strict drop therefore has a witness of size $n-1$. In the large case that is the only possible smaller size. In the small case we reduce the graph to bounded order and test the full budget directly.

**Find small boundaries.** A single maximum matching can contain several selected edges together even when each edge alone causes no problem. To control these simultaneous choices we need cuts with few possible crossing edges. The matching dual in [§3](#3-dual-tree-and-the-sharp-odd-column-theorem) gives a tree metric. Clipping the paths of two matchings to the same part of the tree cancels their common vertex potentials. The remaining terms bound the number of vertices between cuts and near each cut. This gives the [chain in §4](#4-a-bounded-width-chain-inside-an-elementary-graph).

**Keep compatible choices together.** The witness crosses none of the chain cuts, but a perfect matching (PM) may cross a cut several times. The [dynamic program in §5](#5-computing-on-the-chain) records the best overlap for each *exact crossing set*. Equal sets let us splice the two sides. Sections 6–7 show how to run the search in several components at once, and §8 bounds its cost.

### Decisions by graph class

An edge is *allowed* if some maximum matching contains it. Other real edges are *forbidden* and remain selectable for the witness. A matching-covered graph is connected and every edge lies in a PM. A brick is a 3-connected bicritical graph, meaning that deleting any two vertices leaves a PM. Contractions temporarily allow parallel edges with distinct identities.

The first two rows apply to every graph class in the table. In the remaining rows $c$ is part of the input. Here P means deterministic polynomial time.

| Graph class and slack | Strict drop | Full budget |
| --- | --- | --- |
| All classes, fixed $c=3$ | P | P |
| All classes, each fixed $c\ge4$ | P | P |
| General, arbitrary deficiency, input $c$ | NP-complete | NP-complete |
| Has a PM, forbidden edges permitted, input $c$ | NP-complete | NP-complete |
| Matching covered, input $c$ | NP-complete | NP-complete |
| Bricks, input $c$ | NP-complete | NP-complete |
| Planar, arbitrary deficiency, input $c$ | unresolved here | NP-complete |
| Planar with a PM, or planar matching covered, input $c$ | unresolved here | unresolved here |
| Planar bricks, input $c$ | unresolved here | unresolved here |

All unresolved entries are in NP. The fixed-slack theorem also covers $c=1,2$.

A YES order is the number of vertices of a graph admitting a strict drop. Bricks have unbounded YES orders for $c=3$ and for every fixed $c\ge4$, since the same score-two witnesses work at all larger fixed slacks once $n\ge c$. Planar bricks have bounded YES orders for $c=3$. We leave open whether the ceiling is sharp or persists at $c=4$.

**Structure at $c=3$.** Positive bricks have unbounded order even with a chain of arbitrarily many unit-mass cuts (§9). Positive planar bricks have order at most **8430** by the rational argument in §10. The optional **198** bound uses an additional half-integrality theorem. Every positive elementary instance has a chain with bounded differences and bounded allowed edge boundaries. Its cuts are closed under the unknown witness and need not be tight.

The sharp bounds are eight for a deletion class or port set and six for the allowed degree of an exposed vertex. A local factor-critical column with $p$ holes and internal score at most two has sharp order bound $5p$. In the actual Gallai–Edmonds deficient region $p\le3$, so the bound there is **15**, attained at deficiency one.

**Scope and sources.** Section 11 distinguishes failed approaches at fixed slack from the hardness proof for input $c$. The [verification record](#12-verification-record) and [Lean 4 formalization](#13-lean-4-formalization) describe different checks. This report has not been independently refereed.

The [literature notes](literature.md) distinguish neighboring problems. The starting definitions and several basic lemmas follow the [earlier note](../top_end_general/report.md). We include the proofs needed below and use finite LP duality, polynomial-time weighted matching, elementary graph theory and the NP-completeness of Balanced Biclique. We use the standard characterization of bricks above and the absence of a nontrivial tight cut in a brick.

### Conventions and reduction

To replace a search over many sizes by one overlap test, we need both the correct size and the exact cost of augmenting at that size.

**Lemma (drop and overlap).** Let $G$ be a finite simple graph with maximum matching size $n\ge1$, and take an integer $1\le c\le n$. Let $\ell(M)$ be the least number of new edges on a simple augmenting path for $M$, or $+\infty$ at a maximum matching. Put $R=\max_{\lvert M\rvert=n-1}\ell(M)$. For every matching $W$ of size $n-1$, its maximum overlap score and shortest cost satisfy

$$
\begin{aligned}
\tau(W)&=\max_{F\text{ maximum in }G}\lvert F\cap W\rvert,\\
\ell(W)&=n-\tau(W).
\end{aligned}
$$

A matching of size below $n$ with $\ell(M)>n-c$ exists exactly when $R\ge n-c+1$, equivalently when some matching $W$ of size $n-1$ has $\tau(W)\le c-1$. If $n\ge2c-1$, the minimum size subject to the path restriction is either $n-1$ or $n$.

**Proof.** We first increase the size without shortening the cheapest augmentation. We then compare a shortest flip with a maximum matching attaining the best overlap.

**Bound the deficiency of a witness.** If $\lvert M\rvert=n-q$ with $q>0$, the symmetric difference with a maximum matching supplies at least $q$ disjoint augmenting paths. Their new edges all belong to that maximum matching, so $q\ell(M)\le n$. When $n\ge2c-1$, twice $n-c+1$ exceeds $n$. Thus $q\ge2$ is impossible under the restriction in this range.

**Reach size $n-1$.** Two successive shortest flips of costs $a,b$ increase the size by two. The symmetric difference of the first and last matchings contains at least two disjoint paths augmenting the first, using at most $a+b$ new edges together. Hence $2a\le a+b$ and $b\ge a$. Iterating up to size $n-1$ preserves the restriction. This proves the equivalence with $R\ge n-c+1$.

**Compare the costs.** Flipping a shortest augmentation for $W$ produces a maximum matching retaining exactly $n-\ell(W)$ edges of $W$. Thus $\tau(W)\ge n-\ell(W)$.

Conversely, take a maximum matching $F$ attaining $\tau(W)$. An augmenting component of its symmetric difference with $W$ uses only edges of $F\setminus W$ as new edges. Thus $\ell(W)\le n-\tau(W)$. Together the inequalities give equality, and the integer threshold gives precisely $\tau(W)\le c-1$.

On the four-vertex path the score is zero, so the identity gives cost two. Closing the cycle raises the score to one and lowers the cost to one.

### Certificates and small instances

**Verify any proposed matching.** For nonmaximum $M$, minimize $\lvert F\setminus M\rvert$ over matchings of size $\lvert M\rvert+1$. Adjoin $N-2(\lvert M\rvert+1)$ independent dummies adjacent to all real vertices and optimize a PM, charging only new real edges. The same flip and component argument gives exactly $\ell(M)$. This proves polynomial NP verification at any radius.

**Cap equal neighborhoods.** Vertices with the same open neighborhood form an independent twin class. For neighborhood $L$ retain at most $\lvert L\rvert+2$ copies. At most $\lvert L\rvert$ are matched, and a simple augmentation uses at most two other copies. Relabeling the matched copies and then the free endpoints preserves matching size and shortest cost in both directions.

**Handle $n<2c-1$.** The endpoints of a maximum matching cover all edges. Outside this cover of size $2n$ there are at most $2^{2n}$ types of degree at most $2n$. Capping classes of these degrees leaves bounded order for fixed $c$, so exhaustive matching and path tests give the full answer. At radius zero the empty matching suffices. For $c=3$ the small cases are $n=3$ (value zero) and $n=4$ (radius one, find the smallest maximal matching by this kernel).

### A deficiency bound after capping

For the large case cap only classes of degree at most $2h+2$. After capping, each neighborhood of that degree has multiplicity at most its current size plus two. Equality of neighborhoods after capping implies equality before, since every lost class has a retained representative. If a degree decreased, the retained class of a deleted neighbor alone has at least as many members as the entire neighboring class.

Suppose $n\ge h+2$ and a witness of size $n-1$ survives. Number a shortest augmenting path $0,\ldots,2j-1$, where $j\ge n-h$. The other $d$ exposed vertices cannot see an exposed vertex, since that would cost one.

A neighbor at position $2i$ gives an augmentation costing $i+1$ by following the path to its first end. A neighbor at $2i+1$ gives cost $j-i$ toward the other end. Each parity permits at most $j-(n-h)+1$ positions. Including the $2(n-j)$ off-path matched vertices, all neighbors of these exposed vertices lie in a common set of size at most $2h+2$. Counting its subsets and the copies of each type gives

$$
d\le(2h+4)2^{2h+2}.
$$

From now on $d$ refers to the capped graph. At $h=0$ the overlap test just asks for $n-1$ disjoint forbidden edges. For $h\ge1$ and $n\ge2c-1$ the hypothesis $n\ge h+2$ holds.

## 2. Elementary structure and sharp bounds

A graph $K$ with a PM is *elementary* if its allowed spanning graph $H$ is connected. Write $\delta S$ for the edges with exactly one endpoint in the shore $S$. In a graph of even order a cut is odd when its shores are odd. An odd cut is *tight* if every PM crosses it once, and nontrivial if each shore has at least three vertices. We will need bounds on the number of possible neighbors of a hole and on the number of vertices that behave alike under pair deletion. We keep the forbidden edges of $K$ in both tests.

### Deficiency and exposure

**Find the odd components.** Let $o(G-X)$ count the odd components after deleting $X$. Each such component needs a vertex of $X$ to avoid an exposure. This gives the lower bound on deficiency in

$$
d=\max_X\bigl(o(G-X)-\lvert X\rvert\bigr).
$$

For equality, induct on the order, starting with the empty graph. Choose a maximizing set $X$ of greatest size. Every remaining component is odd, since moving a vertex of an even component into $X$ would preserve or increase the expression.

Each odd component $Q$ is *factor-critical*, meaning that $Q-x$ has a PM for every vertex $x$. Otherwise induction on $Q-x$ and parity give a set $Y$ leaving at least $\lvert Y\rvert+2$ odd components there. Adding $Y$ and $x$ to $X$ contradicts the choice of $X$.

Call vertices of $X$ rows and the components columns. Every subset of rows sees at least its size in columns, since removing that subset from $X$ would otherwise improve the maximum. Hall's theorem assigns all rows to distinct columns. Factor-criticality completes the matching with one exposure per unused column and proves equality.

**Locate all possible exposures.** From unused columns follow nonassignment links to rows and assignment links to columns. Flipping a search path can free any reached column. Factor-criticality then allows any vertex in it to be exposed.

Every maximum matching attains the component bound, so each row must take a distinct column. Unreached rows see no reached column and exhaust the unreached columns. Thus the reached columns form exactly the set $D$ of exposable vertices. The reached rows are $B=N(D)\setminus D$, and the rest $C$ has a PM. There are $\lvert B\rvert+d$ components of $D$.

Every nonempty subset of $B$ sees strictly more columns than its size. A path first entering it uses a column outside its assigned columns. Hall now permits forcing any one row contact or avoiding any single column. Every internal edge $xy$ of a factor-critical column occurs in a near-perfect matching (near-PM) there. In a PM missing $x$, replace the edge at $y$ by $xy$.

To bound the allowed degree of a hole, we count how many other vertices can be exposed without retaining too many matched pairs.

**Exposure lemma.** Let $M$ be a matching leaving just $z$ uncovered in a finite graph of order $2m+1$, and let $h\ge0$ be an integer. There are at most $2(h+1)$ vertices $x$ for which deleting $x$ leaves a perfect matching and every such matching shares at most $h$ edges with $M$.

**Proof.** Assign each exposable vertex an upper bound on the number of original pairs we must lose to expose it. We first construct the bounds in one factor-critical column and then account for moving between columns.

**Grow an odd ear.** In a factor-critical graph start with $\{z\}$, closed under mates. Choose a boundary edge to a new vertex $x$ and compare $M$ with a PM missing $x$. The even alternating path from $z$ to $x$ ends with a matched edge. After its last old vertex the suffix consists of whole pairs. Close it back to the old set by the boundary edge. The resulting odd ear may have coincident endpoints.

If $a$ pairs have been processed, every old vertex can be exposed within the old set at a cost of at most $a$ lost pairs. On an ear with $p$ new pairs, enter from either end. The even positions from the two ends expose two new vertices at each cost at most $a+i$, for $1\le i\le p$. This gives the successive upper bounds $0,1,1,\ldots,m,m$.

**Pass between columns.** In a general graph use the assignment of $M$, rooted at its unique unused column. Process reached columns in search order. The root uses the ear argument. Each later column with $p$ pairs has a new assigned row. A path flip exposes its old contact by changing at most the $a$ previous pairs and the new row edge. Earlier columns can be rematched after deleting their new contacts.

Growing ears inside this column gives bounds $a+1,a+2,a+2,\ldots,a+p+1,a+p+1$. Unexposable rows and the even remainder need no entries. There are at most two entries per positive cost and one at zero. A qualifying vertex must cost at least $m-h$ lost pairs, so at most $2(h+1)$ qualify.

### Deletion classes

**Identify the classes.** In an elementary $K$ two vertices belong to the same class if equal or if their joint deletion leaves no PM in $K$. Apply the decomposition above to $K-u$. The even remainder is empty. Indeed, every PM of $K$ restricts to a maximum matching of $K-u$, and the remainder has no allowed edge leaving it, even to $u$. A nonempty remainder would disconnect $H$.

The class of $u$ is $A=\{u\}\cup B$. Its deletion leaves $a=\lvert A\rvert$ odd factor-critical columns. Deleting two rows together leaves too few rows for the columns. Repeating at each vertex proves transitivity. For a non-elementary graph with a PM the same argument works within the allowed component containing $u$, which avoids the even remainder. The column count also shows that adding any edges among the rows simultaneously preserves all PMs.

**Project onto the columns.** The assignments of $A$ to the columns form a connected balanced bipartite graph with strict surplus on each proper nonempty row subset. Indeed, the projected allowed graph is connected and covered, and equality would isolate a balanced block. Every row-column contact extends by Hall and factor-criticality, even if initially outside the projection. Edges within $A$ are forbidden and each column cut is tight.

**Count the selected contacts.** In a graph of even order a near-PM leaves two holes. Let a near-PM $W$ expose $u,v$ in $K$ and have maximum overlap at most $h$ with PMs of $K$. For any deletion class $A$, write $e$ for its number of holes, $f$ for its selected row-row edges and $p_i$ for the number of contacts plus holes in column $i$. Each $p_i$ is positive and odd. The $a-e-2f$ contacts and $2-e$ column holes give

$$
\sum_i p_i=a+2-2(e+f).
$$

Thus $e+f\le1$. At most one column has $p_i=3$ and all others have one. If $p_i=1$ with one selected contact, a PM can copy that contact and every internal selected edge. Hence the column has size at most $2h-1$.

**Price a partial assignment.** Mark projected pairs with a selected contact and let $w_{ij}$ be their indicator weights. A maximum-weight assignment has score $s\le h$, since distinct assigned contacts can be realized together. Number it diagonally, contract diagonal pairs and use arc weights $w_{ij}-w_{jj}$. Every arc lies on a cycle and the projection is connected, so the digraph is strongly connected. A positive cycle would improve the assignment.

Let $p'_i$ be the maximum walk weight starting at $i$, including the empty walk. With $q_j=w_{jj}-p'_j$ we have $p'_i+q_j\ge w_{ij}$ and the potentials total $s$. A simple path between any two indices has weight at least $-s$. Thus the integral row potentials differ by at most $s$. Shift them to $0\le p'_i\le s$, so $q_j\ge-s$.

A marked partial assignment missing $k$ rows and columns has at most $(k+1)s$ edges, since the omitted potentials sum to at least $-ks$. There are at least $a-2$ marks with distinct rows and columns even if three contacts meet one column. If $e=1$ there are $a-1$. Applying the exposure lemma to $W$ on $K-u$ and $K-v$ also bounds the distinct allowed neighbors of each hole. Together these estimates give

$$
\begin{aligned}
a&\le3h+2,\\
a&\le2h+1 &&\text{if }e=1,\\
\deg_H(u),\deg_H(v)&\le2(h+1).
\end{aligned}
$$

### Equality at score two

**Eight rows.** Use row levels $0,0,1,1,1,2,2,2$ and column levels $0,0,0,1,1,1,2,2$. Include all pairs with row level at least column level. The largest row level in a subset proves strict surplus. Match three level-one rows to level-zero columns and three level-two rows to level-one columns. Join the two level-zero rows by a forbidden selected edge. The last two columns are holes. Every assignment has total level difference two, bounding the score. The rows form an eight-element class.

**Eight ports.** Replace the row pair by two contacts to a new isolated pair accessible from every row. Both contacts are forbidden because the columns need all rows. The eight rows are the ports of this pocket, in the terminology of [§6](#6-localizing-an-active-allowed-component).

**Six neighbors and five rows.** For exposed degree six take $K_8-uv$ and match the six remaining vertices. No PM can take all three edges. For a hole class of five use levels $0,1,1,2,2$ against $0,0,1,1,2$. Select four one-level steps and leave the first row and last column free. The same largest-level check gives strict surplus.

## 3. Dual tree and the sharp odd-column theorem

We need a distance that measures how much of a matching can lie between two cuts. The odd-cut variables of the PM linear program provide this distance once their shores are nested or disjoint.

For nonnegative edge weights on a graph with a PM, take unrestricted vertex potentials $y_i$ and a laminar family of nontrivial odd shores with masses $z_S>0$. We show that we can choose them so that for each edge $ij$ we have

$$
\begin{aligned}
y_i+y_j&\ge w_{ij}+d_z(i,j),\\
d_z(i,j)&=\sum_{S\text{ separating }i,j}z_S,\\
\sum_i y_i-\sum_S z_S&=\tau=\max_{F\text{ a PM}}w(F).
\end{aligned}
$$

### Obtaining a laminar dual

**Contract a tight cut.** Consider the polytope $x\ge0$ with vertex sums one and odd cut sums at least one. We prove integrality at extreme points by induction on the order, starting with the empty graph and a single pair. If a nontrivial odd cut is tight at $x$, contracting either shore gives a feasible point. Each odd cut lifts because the contracted shore is odd. Both projections are mixtures of PMs by induction.

In either mixture the probability of choosing crossing edge $e$ is $x_e$. These probabilities sum to one. Choose the same crossing edge on both sides, then sample the two PMs independently conditional on this choice. Keep the edge identities when splicing.

The splice keeps the crossing edge once and preserves all internal edge marginals. Its incidence vector has expectation $x$. Extremality forces every term of the combination to equal $x$, proving integrality in this case.

**Perturb when every nontrivial odd cut is strict.** A degree-one support vertex forces an isolated unit edge. Every other connected support component has minimum degree two. More edges than vertices give a nonzero kernel vector of the unsigned incidence matrix. If the counts agree, the component is a cycle, and an even cycle also gives such a vector.

Small perturbations in both directions along the vector preserve the vertex sums, nonnegativity and all strict cut inequalities. This contradicts extremality. An odd cycle component violates its own cut inequality. Only unit edges remain, so LP duality gives the displayed dual.

**Uncross the shores.** Orient cuts away from a root and minimize $\sum_S z_S\lvert S\rvert(\lvert V\rvert-\lvert S\rvert)$ among optima. For crossing shores subtract the smaller mass from both. Add that mass to the intersection and union for odd intersection, or to the two differences otherwise. The new cut indicators have no larger sum on any pair. Absorb a singleton cut by subtracting its mass from the singleton's potential.

The secondary objective decreases by at least twice the moved mass times the product of the sizes of the differences in the first case, or of the intersection and exterior in the second. Hence the family is laminar. Merge complements giving the same split.

### From a dual to distances

Put $\sigma_{ij}=y_i+y_j-d_z(i,j)-w_{ij}$. Summing over **every** PM $F$ gives

$$
\begin{aligned}
\tau-w(F)&=\sum_{ij\in F}\sigma_{ij}\\
&\quad+\sum_S z_S(\lvert F\cap\delta S\rvert-1).
\end{aligned}
\tag{1}
$$

An optimal PM uses tight edges and crosses each positive cut once. For $\tau\le2$, mass above one forces tightness. A cut of mass strictly above one half permits only one or three crossings, and no two such cuts can both be tripled. A mass-one triple requires score zero. At mass exactly one half, (1) still permits five crossings.

If deleting $i,j$ leaves a PM, sum the edge inequalities over that PM. Every odd cut failing to separate the deleted vertices must still be crossed, so

$$
y_i+y_j\le\tau+d_z(i,j).
\tag{2}
$$

Realize $d_z$ on the inclusion tree of positive shores and the full set. Give each edge its shore mass as length and put each vertex label at the smallest node containing it. Several labels can coincide. For any tree point $t$ put $b_i(t)=y_i-d_z(i,t)$. For deletable pairs, (2) and the triangle inequality give $b_i(t)+b_j(t)\le h$ if $\tau\le h$. For an edge whose tree path passes through $t$, including an endpoint, the sum is at least $w_{ij}$.

**Locate the low points.** Call a point *low* if all adjusted potentials are at most $h$. The threshold is $h$, even when some adjusted potentials exceed $h/2$. If $b_x(t)>h$, every vertex outside the deletion class of $x$ has strictly negative adjusted potential. Every edge routed through $t$ must therefore meet that class. This includes forbidden edges when we take the dual on the entire elementary graph.

**Specialize to bicritical graphs.** In a bicritical graph of order at least four, all classes are singletons and deleting one vertex leaves a connected factor-critical graph. No nontrivial cut can be covered by one vertex. Applying this to an incident tree edge shows that every point, including every node, is low. In a one-node tree a star cannot have a PM of size two.

Each vertex $i$ has at least two neighbors. Add the two incident inequalities, choosing the specified neighbor if $i$ is on a unit-weight edge. Apply (2) to the neighbors and use the triangle inequality. This gives $y_i\ge-h/2$ in general and $y_i\ge(1-h)/2$ at the endpoint of a unit edge.

### Factor-critical columns, all fixed scores

A bound on internal overlap must control the whole column even when the selected matching leaves several holes.

**Theorem (odd columns).** Let $Q$ be a finite factor-critical graph, so deleting any vertex leaves a PM. Let $L$ be a matching in $Q$ leaving a set $T$ of $p$ vertices uncovered. If every matching covering all but one vertex of $Q$ shares at most $h$ edges with $L$, for an integer $h\ge0$, then

$$
\lvert L\rvert\le ph,\qquad \lvert Q\rvert\le p(2h+1).
\tag{3}
$$

**Proof.** We turn near-PMs into PMs by adjoining an apex, then charge the positive cut terms to uncovered vertices. The one-vertex case is immediate, so assume $\lvert Q\rvert\ge3$.

**Add the apex.** Adjoin a universal vertex $a$ and put weight one exactly on $L$. The cone is bicritical. Deleting the apex and one vertex works by factor-criticality. For two ordinary deletions start with a PM missing the first and give the second's mate to the apex. Each PM of the cone scores at most $h$, so the low-point bound gives $y_a\le h$.

**Charge the cuts.** Put $t_S=\lvert L\cap\delta S\rvert$. Summing the edge inequalities over $L$ gives

$$
\lvert L\rvert\le\tau-y_a-\sum_{x\in T}y_x+\sum_S z_S(1-t_S).
$$

Orient shores away from $a$. Each positive term has $t_S=0$, so the odd shore contains an odd number of holes. Its mass is counted at least once in $\sum_{x\in T}d_z(a,x)$. The unpaid apex edges bound this sum by $p y_a+\sum_{x\in T}y_x$. Substitution gives $\lvert L\rvert\le\tau+(p-1)y_a\le ph$. Counting the $p$ holes and both ends of each edge proves the order bound.

**Sharpness for every odd $p$ and $h\ge1$.** Make $p$ arms, each starting with a terminal followed by $h$ successive disjoint selected pairs. Join consecutive levels completely, beginning with the terminal to the first pair. Make all last pairs together a clique.

After deleting one vertex, propagate a single unmatched vertex along each untouched arm from its terminal, leaving one at the last level. On the damaged arm stop at the deletion by matching into the surviving member of that level, then use whole pairs thereafter. If the terminal was deleted use all its pairs. Pair the even number of leftovers in the clique. This proves factor-criticality.

Conversely, each untouched arm must propagate one vertex at each step and cannot use a selected pair. Only the arm of the deleted vertex can score. Deleting its terminal attains $h$. At score two the orders for $p=1,3,5$ are $5,15,25$. The order-25 example is local.

### Actual deficient region

**Complete the graph.** Adjoin $d$ independent dummies adjacent to every real vertex, obtaining $P$. Its PMs restrict exactly to maximum matchings of $G$. A witness of size $n-1$ extends to cover all dummies with two real holes. Only real edges score.

If $d>0$, the deficient allowed component consists of $B,D$ and the dummies by §2. Other allowed components lie in $C$. Each dummy can meet any vertex of any column of $D$, so all near-PMs of each column are tested.

**Count holes.** Put $b=\lvert B\rvert$ in this count. There are $k=b+d$ columns and as many rows, including the $d$ dummies. All contacts into a column come from these rows. Suppose $l$ rows go to $C$, $e$ are holes, $f$ row pairs are selected and $o$ holes lie in $D$. Counting contacts and holes in the columns gives

$$
\sum_i p_i=k-l-e-2f+o\le k+2.
$$

Each $p_i$ is positive and odd. All are one except possibly a single three. Thus (3) gives order at most 15 at score two in this region. The three-arm construction itself gives an actual drop at deficiency one with internal order $6h+3$.

**Bound the rows.** At least $b-2$ distinct real contacts remain after dropping repeated columns. Indeed $l+e+2f\le o\le2$, and two repetitions require $l+e+2f=0$. The assignment graph with dummies is connected and covered. Mark the selected real contacts. Its optimal score is at most $h$. For $t\ge b-2$ distinct marks the §2 potential estimate gives $t\le h+(k-t)h$, hence

$$
b\le2+(d+3)h.
\tag{4}
$$

**Use universal dummy rows.** Normalize the assignment potentials so the minimum row potential is zero. For every dummy $j$ and column $i$, we have $q_i\ge-p'_j$. Pair the missing columns arbitrarily with the missing rows of the partial assignment. Every missing dummy contributes a nonnegative sum with its partner. At most two missing real rows contribute at worst $-h$ each. Thus $t\le3h$ and $b\le3h+2$.

This strengthens (4) and the implementation's bound $d+3h+2$. The code's order cutoff $30h+3$ is also conservative by (3). Together with capping, these bounds control the real order of the deficient component.

## 4. A bounded-width chain inside an elementary graph

To enumerate a witness one piece at a time, we must bound both the number of vertices paired in a step and the number of edges a PM can use across the boundary.

**Chain lemma.** Let $K$ be a finite simple graph of order $2m$ with a perfect matching (PM) and connected spanning graph $H$ of edges belonging to PMs. Let $W$ be a matching leaving two holes, and suppose every PM of $K$ shares at most $h$ edges with $W$, for an integer $h\ge1$. Set

$$
\begin{aligned}
B_0&=(3h+2)(2h+2),\\
L&=20(B_0+2)(h+1),\\
D_0&=L^2+2(2h+2)^2.
\end{aligned}
$$

There is a nested chain from the empty set to $V(K)$ with successive differences of size at most $L$. Each intermediate shore separates the two holes, has no crossing edge of $W$ and has at most $D_0$ crossing edges of $H$ in the original graph.

At $h=2$ the constants are $48,3000,9000072$. Section 5 will enumerate candidate shores using these bounds without enumerating dual solutions.

**Proof plan.** Weight **all** edges of $W$ by one, including forbidden ones, and all others by zero. A cut is *closed* when no edge of $W$ crosses it. A *split* is a closed nontrivial tight odd cut. We first work without splits. We find low points on the dual tree, count labels between them by clipping matching paths, and bound the span of crossing edges. Finally we restore splits by contraction and concatenation. The proof uses no search algorithm.

### 4.1 Split-free pieces

If the order is at most $2B_0$, take a single difference. Otherwise suppose the graph has no split.

**Find a large column.** For each deletion class $A$, one component of $K-A$ contains all but at most $B_0$ vertices of $K$. For a singleton class this follows from factor-criticality. Otherwise every column with $p_i=1$ and a contact has size at most $2h-1$ by §2. A column with one hole and no contact must be a singleton. A larger one would give a split since its complement has at least three vertices.

Only the single $p_i=3$ column can be larger. With $\lvert A\rvert\le3h+2$, the rows and small columns together occupy at most $B_0$ vertices. The order assumption forces a large column, containing more than half the labels.

**Find a low center.** At a point of the dual tree that is not low, every edge routed through the point meets one deletion class. The large column for that class is connected by edges avoiding it, so it lies entirely in one direction. At a node none of the column's labels can sit at the node, since an internal edge would traverse it.

A centroid node has at most half the labels in each branch. Find one by moving into an overweight branch until none remains. The large-column property forces this node to be low.

**Choose candidate cuts.** A closed positive cut separates the holes by parity, so it lies on the path between their labels. It has mass at most $h/2$ by (1), since some PM must cross at least three times in the absence of a split. Call it *deep* if both shores have more than $B_0$ labels. Its midpoint is low by the large-column property. At most $2B_0$ other closed positive cuts occur, by strict nesting from either end. Duplicate masses were merged, so these cuts are distinct bipartitions.

**Trim the ends.** From each hole label that is not low, walk toward the centroid to the first low point, which exists by continuity. Remove the direction toward the hole there, retaining the low point. If it is a node, remove only the incident branch just traversed.

On the last open edge portion before the low point, the cut is covered by one class. Its large column lies on the centroid side because it has more than half the labels. Hence at most $B_0$ labels are removed. Rooted at the centroid, the two removed subtrees are nested or disjoint. Keep only maximal removals. No deep midpoint is lost.

Each surviving hole $u$ is low at its own position. An incident edge inequality and the upper bound $h$ on the neighbor's adjusted potential give $y_u\ge-h$.

### 4.2 Counting labels in a portion of the tree

**Choose the portion.** Take the remaining tree, optionally intersected with the inward half-trees at one or two deep midpoints. There are at most four boundary directions, two from trimming and two from deep cuts. Every boundary point is low. A cut at a node means the limit along the specified incident edge, retaining the node labels. An optimal PM $F$ has exactly one crossing in each boundary direction.

**Clip the paths.** For every edge of $F$ or $W$, retain the part of its tree path in this portion. Count paths with an inside endpoint and paths between distinct removed directions, even when their intersection is just a node. Ignore paths wholly in one removed direction. This rule accounts for edges with both endpoints outside.

Give each inside endpoint its potential $y$ and each outside endpoint $x$ its adjusted value $b_x(t)$ where the path enters. Subtracting the two outside lengths from the edge identity leaves the endpoint sum equal to the weight plus the clipped length plus the original slack. The slack vanishes on $F$.

**Compare endpoint sums.** Subtract the two matching sums. The inside labels cancel except for at most two holes. We bound the number of retained $W$ edges, each of weight one, by dropping their nonnegative slacks. The endpoint and weight terms have the following bounds.

* The retained $F$ edges have total weight at most $h$.
* Each surviving hole has potential at least $-h$, costing at most $2h$ in all.
* Each outside $F$ endpoint has adjusted value at least $-h$. At the same point the opposite endpoint has adjusted value at most $h$, and their sum is nonnegative. The four directions give at most four such endpoints.
* Outside $W$ endpoints have adjusted value at most $h$. There are at most $2B_0$ of them because the deep cuts are closed and the two trims remove at most $2B_0$ labels.

**Compare lengths.** Each positive-length tree edge portion is traversed once by $F$ and with its original crossing multiplicity by $W$. Thus only closed cut portions can contribute positive excess length for $F$. Shallow closed mass totals at most $2B_0(h/2)=B_0h$. If $Z$ is the length from deep cuts in the portion, the number of counted $W$ edges is at most

$$
h+2h+4h+2B_0h+B_0h+Z.
\tag{5}
$$

Every inside label except a hole is accounted for. Twice (5), plus two for holes and even adding back the $2B_0$ trimmed labels, bounds the original labels in the corresponding interval. This is at most $L$ whenever $Z\le6h$. We used neither a lower bound on nonzero mass nor a bound on the number of off-path blossoms.

**Bound a difference.** Take the deep midpoints in order. Between consecutive midpoints, or from a midpoint to an end, $Z\le h$. If there are none, $Z=0$. The estimate gives the difference bound.

**Bound crossing endpoints.** Suppose an edge path traverses two low points $s,t$ in order. The adjusted values of its endpoints at the respective nearer points are each at most $h$. Their sum is at least $d_z(s,t)$ by the edge inequality. Thus $d_z(s,t)\le2h$.

For a deep midpoint $t$, take in each direction on the hole path the first deep midpoint more than $2h$ away, or the end if none exists. No edge crossing at $t$ reaches beyond either chosen midpoint. In each direction the intervening deep mass is at most $2h+h$, allowing for the last midpoint and the two half edges. Hence $Z\le6h$. All crossing endpoints together occupy at most $L$ labels, proving the split-free assertion.

### 4.3 Restoring splits

**Contract a split.** Recursively contract the opposite shore to an exposed marker in each child. Retain all internal edges and only allowed crossing edges, with their identities. Every child PM lifts by completing the opposite side at its chosen crossing edge, since that edge is allowed. Conversely every PM projects by tightness. The contracted allowed graph is connected.

The internal part of $W$ leaves the marker and one local hole exposed. Lifting a PM shows that its score is at most $h$. Any closed cut separating the child holes lifts to a closed cut separating the parent holes. Tightness also survives lifting.

**Count original crossings.** Each lifted split has at most $(2h+2)^2$ allowed crossing edges. Contract either shore of that original cut and apply the §2 degree bound at the marker. This bounds the distinct endpoints on each side. Simplicity of the original graph bounds their pairs.

**Concatenate the chains.** Each child has smaller order. The two holes order the pieces linearly since each child inherits one hole and a marker. There are at most two markers per piece because all markers are holes. The outside sets they represent are end intervals bounded by already lifted splits.

Give each terminal piece its split-free chain. For any new intermediate cut, at most $L^2$ original crossings join ordinary vertices of the piece. All other crossings use at least one of the two old interfaces. Thus parallel edges at markers are charged to those interfaces, with no simplicity assumption on contractions. The total is at most $D_0$. Concatenate in order, discard artificial labels from the differences and delete duplicate shores. This proves the chain lemma.

**Consequence.** In the chain order, a cut partway through a difference has at most $2D_0+L^2$ allowed crossing edges. Keeping earlier endpoints of crossing edges plus the next vertex gives a path decomposition of bounded width. Thus for fixed $h$ the allowed graph of a positive elementary instance has bounded cutwidth, including for bricks and matching-covered graphs. Arbitrary forbidden networks among many allowed components need not have bounded treewidth.

## 5. Computing on the chain

For an elementary piece we allow a subgraph of selectable edges, two prescribed holes, and unit rewards on specified selectable edges with a lower target. The PM test always uses $H$. The structural theorem uses the elementary supergraph $K$ containing the selectable edges, even when the selectable subgraph is much smaller. The task is to find a matching covering all but the two holes, meeting the reward target and sharing at most $h$ edges with every PM.

### State and transition

**Invariant.** At a shore $S$ the selected prefix pairs all nonholes of $S$ internally. For each possible crossing set of a global PM, store the largest overlap of its interior with the prefix. The indices are

$$
\mathcal I(S)=\{F\cap\delta_H S\mid F\text{ is a PM}\}.
$$

There are at most $2^{D_0}$ indices. To test an exact crossing set, check that its edges are disjoint, delete their endpoints and require PMs on both remaining shores. Branching on including or excluding boundary edges with residual matching tests lists exactly these indices.

**Initialize and extend.** Start once at the empty shore with the empty selection and score zero. Add at most $L$ labels at a time. Each intermediate shore must be odd, contain the first hole, exclude the second and have allowed boundary size at most $D_0$. Pair all nonholes of the difference internally by selectable edges. Only the witness must close these cuts.

Discard any prefix scoring more than $h$ against a global PM. Adding selected edges cannot lower that score. For a surviving prefix recompute the vector by weighted matching after removing the corresponding crossing endpoints for each index. At equal vector and shore keep a representative of greatest reward. At the full shore test the reward target.

### Correctness

**Splice at a fixed crossing set.** Every feasible interior splices to every compatible exterior with that set. Thus two prefixes with the same vector give the same maximum total score for each fixed future selection. The same holds after conditioning on any outer crossing set, since for nested shores this condition depends only on the old crossing set and the exterior.

It follows that replacing a prefix by one with equal vector and greater reward cannot lose a better continuation. Two edges that occur with different old crossing sets are never assumed to occur together. This accounts for triples and larger simultaneous conflicts.

**Conclude both directions.** A terminal state gives a matching with the required holes, global score and reward. Conversely the chain lemma supplies a sequence of permitted differences for any witness. Each prefix passes the score test and replacement preserves a valid continuation. Thus the search accepts exactly when a witness exists.

### Cost

On a fixed spanning tree of $H$, the membership of one vertex and the at most $D_0$ tree edges changing sides determine the shore. The number of shores is therefore polynomial for fixed $h$. Each vector entry is in $\{0,\ldots,h\}$, giving at most $(h+1)^{2^{D_0}}$ vectors per shore.

Even a depth-first implementation revisits a state successfully at most $N+1$ times by strict integral reward improvement. Each visit tries $O_h((N+1)^L)$ differences with bounded local pairing cost. If all remaining labels fit in one difference, taking the last step directly is exhaustive. With cubic matching a loose bound per call is $O_h((N+1)^{D_0+L+10})$.

## 6. Localizing an active allowed component

Use the completion $P$ from §3. Call dummy edges and forbidden real edges *free*, and real allowed edges *paid*. A PM is a union of independent PM choices on the allowed components, and every such union is a PM. The maximum score is therefore additive. Each component containing a selected paid edge contributes at least one, so at most $h$ components carry paid edges. The deficient component has bounded order by §§1–3.

### Two losses in a large component and its pockets

Fix an ordinary allowed component $J$ containing **more than $h$ selected paid edges** of a witness of score at most $h$. Collapse $J$ to one vertex $r$ with the union of its outside neighbors, forming $R$. Exposing $r$ leaves a PM. Let $D_r$ be the factor-critical column of the exposable set containing $r$. Put $U=J\cup(D_r\setminus\{r\})$ and $O=V(P)\setminus U$.

In $R$ there are as many other deficient columns as separator rows. The exterior $O$ has a PM, and all edges from $U$ into $O$ end at separator rows. Suppose $l$ selected edges leave $U$ and $o$ real holes lie in $O$. Every other deficient column without a hole still needs a row. Hence $l\le o$, and $l+o$ is even by parity.

The only alternative to equality is $o=2$ and $l=0$. Then $U$ is perfectly covered. Adjoining an exterior PM copies more than $h$ paid edges, a contradiction. Therefore

$$
l=o\le2.
\tag{6}
$$

Count the inside endpoints of these edges as lost vertices. Together with the $2-o$ holes in $U$ this gives exactly two losses.

Call the components $Q$ of $D_r-r$ *pockets*. Each has a PM and $Q+r$ is factor-critical. Indeed a PM after deleting inside $Q$ must send $r$ into $Q$ by parity. The vertices of $J$ adjacent to $Q$ are its *ports* $T_Q$.

### Completing and projecting the ports

To represent a path through a pocket by a pair of ports, we must ensure that adding those pairs cannot change the PMs used to measure overlap.

**Pocket lemma.** Let $P$ be a finite graph with a perfect matching (PM). Let $J$ be a connected component of the spanning graph of edges belonging to PMs of $P$. Collapse $J$ to a vertex $r$ retaining its outside neighbors. Let $D_r$ be the component containing $r$ in the subgraph induced by vertices exposable by maximum matchings of the collapsed graph. For each component $Q$ of $D_r-r$, let $T_Q$ be the vertices of $J$ adjacent in $P$ to $Q$. Form $K_J$ from $P[J]$ by completing every $T_Q$ to a clique. The PMs of $K_J$ are exactly those of $P[J]$. Each $T_Q$ lies in one deletion class of $K_J$. Deleting any two distinct vertices of $T_Q$ leaves no PM, so none of its pairs occurs in a PM.

**Proof.** First connect the neighbors of $r$ in a pocket by compatible deletions. Then remove the pockets one at a time, preserving the PMs on the remaining vertices.

**Connect the neighbors.** Two neighbors are compatible if deleting both leaves a PM of $Q$. Use the alternating ear growth of §2 in $Q+r$, rooted at $r$ with a fixed PM of $Q$. The first odd circuit through $r$ links its two neighbors. Match the intervening vertices and retain the outside pairs.

Thereafter use a boundary edge from an old vertex of $Q$ to a new one, possible by connectivity of $Q$. For a new ear incident with $r$, the other end is old and different from $r$. Take an old even alternating path from $r$ to that end, then the new ear back to $r$. Deleting the two neighbors on the circuit works again, since apart from $r$ the circuit consists of whole old and new matched pairs.

For an unused adjacency to an already reached vertex, close its old even alternating path to $r$. The initial neighbors of the paths were introduced in earlier ears. Thus the compatibility graph is connected and each neighbor has a partner.

**Preserve the PMs.** Initially no PM uses any pocket boundary. Every PM restricts to $J$, and the exterior rows are needed by their other odd columns. Temporarily delete a pocket without completing any new pairs. Every resulting PM extends by its internal PM. The connected allowed graph on $J$ survives because interior PMs and all pocket PMs combine freely with an exterior PM.

If compatible neighbors attached to distinct jointly deletable ports in this temporary graph, both contacts could be used in a PM before removal. This contradicts the invariant. Transitivity of deletion classes on $J$ and connectivity of the compatibility graph put all ports in one class. Distinct ports sharing one neighbor are linked through its partner.

Completing the class adds no PM by §2, preserving the invariant for the next removal. Finally restrict to $J$, using the PM of $O$. Every completed pair is forbidden, so its endpoints remain in the same class in $K_J$. This proves the lemma.

**Project the witness.** In a pocket with $j$ losses the number of selected contacts has parity $j$. Leave $j$ contacted ports unpaired and pair the rest arbitrarily by clique edges. The only possible shortage is $j=2$ with no contacts. In that case pairing everything elsewhere would give a PM on $J$ copying more than $h$ edges, which is impossible.

Direct losses on $J$ and the unpaired ports give the two holes of a near-PM in $K_J$. Its score is exactly the component's contribution because artificial pairs are forbidden. For a local score cap $s$ every port set has size at most $3s+2$. By §2 at most one row pair per class can be selected, including artificial pairs. Thus each pocket has $j$ or $j+2$ selected contacts. These necessary conditions guide enumeration. A realized branch may use fewer paid edges than predicted.

## 7. Simultaneous localization and the algorithm

Different regions $U$ may overlap. We guess their boundary choices together before solving any single component. This avoids a nesting assumption and limits the interactions that switching forbidden edges outside the components can produce.

### Enumerating the choices

**1. Allocate the score.** Compute real allowed edges by testing $\nu(G-x-y)=n-1$. Calculate $D,B,C$ by vertex-deletion tests and take the ordinary allowed components on $C$. Guess the set of at most $h$ ordinary components with more than $h$ paid edges, called large below. Outside them enumerate disjoint paid edges exactly. There are at most $h^2$ in small ordinary components plus half the bounded real deficient order. Compute their score by weighted maximum matching on the real graph. Choose positive integer score caps $s_J$ for the large components with sum at most the unused budget.

If there is no large component, fill to $n-1$ by a maximum forbidden-edge matching on unused real vertices, trimming any excess. Reject a branch if it cannot reach the required size or exceeds the score budget.

**2. Fix the boundaries.** Guess the two real holes avoiding the fixed paid endpoints. For each large component enumerate the selected edges of its cut $\delta U$ by (6), all free. Require exact agreement on overlapping cuts and disjointness of distinct choices. This determines the two losses for each $U$.

For each $J$ call a pocket special if it contains a loss for that $U$ or meets another large component or contains an endpoint of any guessed boundary edge. There are at most $2+(h-1)+4h$ such pockets for $J$. Enumerate their exact selected contacts from $J$, in numbers $j$ or $j+2$, with the same agreement, hole and disjointness checks. This uses a bounded number of guesses, even if many pockets have the same class. All still unused edges in an enumerated boundary are now prohibited.

**3. Identify the remaining components.** Remove holes and endpoints of all fixed edges. Find the connected components of the remaining free graph outside the large components. A component with no remaining incident free edge to a large component needs an internal free PM. Each other component can see only one large $J$, and lies in a single nonspecial pocket of that $J$.

Indeed, a path starting in $J$ along still available exterior edges cannot leave $U$, and its first step outside $J$ enters a nonspecial pocket. Until returning to $J$ it stays in that pocket, which misses every other large component.

This also rules out a remaining edge directly between two large components. The argument uses cuts of all the large components at once. Vertices of one large component cannot be split among multiple pockets or exterior regions of another, since its allowed edges are connected and none cross those regions in a PM.

**4. Test each group jointly.** Group the remaining exterior components touching $J$ by their pocket in $J$. For such a group $C'$ test the empty option by a free PM. For every pair of available ports test all distinct possible contacts to $C'$ followed by a free PM on the remainder. This treats the entire group jointly, even if it has several connected components.

No selected contact to a nonspecial pocket of its owner was fixed earlier. The cut guesses were included in the special test, and a contact guessed for another large component could touch this owner only by linking the two large components, already covered by an exterior cut or a special pocket.

Fixing other edges with endpoints *inside* an ordinary pocket causes no problem. Those vertices are removed, and its required number of owner contacts is still zero or two by the original projection.

**5. Enforce the required pairs.** In each special pocket enumerate which $j$ of its fixed contacts give projected holes. Force the residual pair, if present, by making it the only selectable edge at both ports. Suppress all selectable edges at projected holes.

For ordinary groups add the realizable port pairs to the original selectable graph on the available vertices of $J$. A group without the empty option is obligatory. If two obligatory groups lie in one deletion class, reject, since at most one selected pair there is possible.

Give every option of an obligatory group unit reward, even if the same pair can be realized in some other way. Its obligatory realization takes precedence. Require total reward at least the number of obligatory groups. Class membership is tested by two-vertex deletions in $K_J$. Run the search of §5 independently with each cap $s_J$.

### Correctness

**Follow a witness.** Every real witness supplies a branch by the counts in §6. Choose its paid edges outside the large components, its boundary edges and the projected holes given by §6. Its remaining contacts pass the group tests, and its local near-PMs meet the caps and rewards. Thus the independent searches can realize the branch.

**Reconstruct a witness.** Each accepted selection uses at most one pair per class by §2 applied to $K_J$ and its near-PM. Thus an optional group cannot be used twice. Since obligatory groups lie in distinct classes and each can earn at most one unit, meeting the reward target pays each one exactly once.

Replace forced pairs by their fixed contacts, install the chosen group matchings, and complete untouched groups and components by their empty options. Every dummy is covered, the two stated holes are real, and every real paid edge lies in the enumerated set or an independently checked component. Independence of PM choices bounds the sum of scores by $h$. Discarding dummy edges gives the required witness. With no large component the same conclusion follows directly from forbidden filling.

## 8. Implementation and polynomial bound

### Running time of the decomposition

Let $M=N+1$ and $d_*=(2h+4)2^{2h+2}$. An upper bound on the number of paid edges to enumerate outside the large components is

$$
\begin{aligned}
P_*&=h^2+(d_*+3h+2)\\
&\quad+(2d_*+3h+2)(30h+3).
\end{aligned}
$$

Enumerating those edges costs $O_h(M^{2P_*})$. Choosing large components and holes costs $O_h(M^{h+2})$ and choosing their cut edges costs $O_h(M^{4h})$. For each large component there are at most $5h+1$ special pockets with at most four contacts each. All pattern guesses use $O_h(M^{8h(5h+1)})$.

The remaining class, adjacency and group tests have constant polynomial exponent, since two contacts and a residual matching test suffice. Chain calls are additive after guessing caps and patterns. In an indexed word model with cubic weighted matching, a loose total bound is

$$
O_h\!\left(M^{\,2P_*+5h+8h(5h+1)+D_0+L+30}\right).
$$

Apart from preprocessing, the small-$n$ kernel contributes a function of $c$ only. Ordered maps or bit costs of labels add polynomial overhead. This establishes the fixed-slack theorem. The bound gives no practical speed estimate.

### Implementation and optional initial search

[poly.py](poly.py) provides `drop(g,c)`, `beta(g,c)` and `decide(g,b,c)` on NetworkX simple graphs. It relabels vertices. It uses matching oracles, bounded local pairings and exact boundary vectors. No SAT solver, PM enumeration or exponential matching-weight oracle is called by the decision procedure. Test infrastructure shares an import file with the solver.

**Search limit.** The optional initial search is cut off after $5000+50N$ recursive nodes and then invokes the decomposition.

**Pruning.** An offending maximum matching forbids each selected $(h+1)$-subset of its intersection. The search records one such subset through the newly added edge. Earlier prefixes are feasible, so such a subset always exists. Each branch either exposes the next vertex or takes an incident matching edge. Pruning is by those necessary constraints, the exposure budget, or the disjoint-clique test. An exhausted search therefore decides correctly.

The setting `shortcut=False` bypasses it. The recursion limit is raised for the search depth. Actual memory and stack limits still apply.

## 9. Brick anatomy and an infinite construction

At score two the dual bounds permit arbitrarily long chains of mass-one cuts. We construct bricks realizing these chains and then ask whether another near-PM in the same brick can have score one. The [three saved graphs](#saved-graphs) and their finite certificates appear separately in §12.

### A strip with an arbitrary number of unit cuts

**Proposition (unit cuts).** For every integer $k\ge1$ there is a nonplanar 3-connected bicritical graph on $2k+10$ vertices with $6k+30$ edges and a matching $W$ leaving two holes whose maximum overlap with a perfect matching (PM) is exactly two. With unit weights on $W$ and zero elsewhere, an optimal PM dual has $k+1$ consecutive unit-mass cuts. For $k\ge2$ every matching leaving two holes in this brick shares at least two edges with some PM.

**Construct the strip.** For $k\ge1$ use positions $0,1,\ldots,k+1$. At every position put a high vertex $H_i$ of potential $3/2$. At each internal position put $L_i$ of potential $-1/2$. At each end add $U,V$ of potential $1/2$ and $A,B$ of potential $-1/2$, with separate copies at the two ends. Include exactly the distinct pairs satisfying

$$
y_x+y_y\ge\lvert i(x)-i(y)\rvert.
$$

**Certify the score.** Select $L_iH_i$ in the interior and $UV,AH$ at each end, leaving the two $B$ vertices. There are $2k+10$ vertices. Use mass one at every consecutive gap, all odd cuts because each end has five vertices and internal positions have two. Every selected edge has potential sum one at distance zero. Other inequalities hold by construction. The potential total is $k+3$, the mass total $k+1$, proving score at most two.

For equality use $UV,AH_0,BH_1$ at the left, $L_iH_{i+1}$ throughout, and $AU,BV$ at the right. This PM copies exactly the two selected edges at the left.

**Check the neighborhoods.** The negative vertices are independent. Each has a clique as its positive neighborhood. An interior low sees three consecutive highs. An end low sees $U,V$ and the two nearest highs.

Every nonempty set of negative vertices has at least its size plus two positive neighbors. For an interior subset take the corresponding highs plus the two just beyond its extreme indices. Each end represented adds its own two vertices $U,V$ and costs at most two lows. If there are no internal members, also use the two nearest highs at one represented end.

**Prove bicriticality.** There are two more positive than negative vertices, so Hall's theorem gives a PM after any two positive deletions. For each actually deleted negative, substitute a distinct fictitious deleted positive neighbor, avoiding any actually deleted positive. This is possible since each has at least three choices.

Match all negatives to the remaining positives as before. For each actually deleted negative, pair its fictitious neighbor with its assigned mate by the clique property. The resulting PM proves bicriticality for all choices of the two deletions.

**Prove connectivity.** The highs induce the third power of a path, connected after at most two deletions. The two vertices $U,V$ at either end see the nearest three highs. Every surviving negative sees at least one surviving positive. Hence the graph is 3-connected and is a brick, including at $k=1$.

**Count edges and crossings.** The highs contribute $3k$ edges and the interior lows another $3k$. At each end the two positive vertices $U,V$ contribute their mutual edge and six edges to highs. The two negative vertices at that end add eight edges. This gives $6k+30$ edges and bounded degree. We make no degree-four claim. The left end contains a $K_{3,3}$ with sides $\{A,B,U\}$ and $\{V,H_0,H_1\}$, proving nonplanarity.

No nontrivial odd cut is tight in a brick, so for each unit cut there is a PM that triples it by (1). The sets of PMs tripling different unit cuts are disjoint. This proves the assertion about arbitrarily long chains.

### Why score one cannot persist in these bricks

In a bicritical graph of order $2m$ consider a near-PM $W$ with holes $u,v$ and maximum score at most $h$. Put $t_S=\lvert W\cap\delta S\rvert$. Summing the inequalities over $W$ and dropping the nonpositive contributions of cuts with $t_S\ge1$ gives

$$
\begin{aligned}
m-1+\sum_{e\in W}\sigma_e
&\le h-y_u-y_v+\sum_{S:t_S=0}z_S.
\end{aligned}
$$

There are at most $m-2$ closed cuts by nesting and the possible odd sizes. In a brick each has mass at most $h/2$. For a near-PM of score at most one in a brick of order $2m$, even the weaker bounds $y_u,y_v\ge-1$ from §3 suffice. Dropping the nonnegative slacks gives $m-1\le1+2+(m-2)/2$, hence $m\le6$. The strip has $m=k+5$, so $k\ge2$ rules out score one. The unbounded family assertion already follows on this tail.

**Finite checks.** The [family log](families.log) records tests through order 50. For $k=1$, the exclusion of score one here uses the unrestricted two-solver test in [the large-case log](large.log). The construction and its displayed score-two witness hold for every $k\ge1$ independently of that run.

## 10. A planar obstruction at three

**Theorem (rational ceiling).** Let $G$ be a finite simple 3-connected bicritical graph with a matching leaving two holes and sharing at most two edges with every perfect matching of $G$. If $G$ has more than **8430** vertices, it contains a subdivision of $K_{3,3}$. Consequently a planar brick with such a matching has order at most **8430**.

**Proof plan.** We bound the number of missing or irregular layers in the dual. A sufficiently long regular interval then forces two bypass edges. These give the nine paths of the subdivision.

### Count the exceptional indices

Write the order as $2m$. Orient closed cuts from the first hole and index them by the $m-2$ possible sizes $3,5,\ldots,2m-3$. Put $z_i=0$ for an absent size and otherwise use its mass. Each mass is at most one. The inequality in §9 and $y_u,y_v\ge-1$ give

$$
\sum_i(1-z_i)+\sum_{e\in W}\sigma_e\le3.
\tag{7}
$$

Call an index bad if $z_i<0.99$ or if it ends a consecutive pair of present cuts whose two intervening vertices have selected-edge slack above $0.01$. Each such index costs at least $0.01$ in (7), since intervening pairs are distinct. There are at most 300 bad indices.

### Extract a regular interval

Fourteen consecutive good indices give thirteen two-vertex layers with selected pairs. No other positive cut separates the members of a layer. Indeed, a compatible cut splitting the pair must keep each of the two outer regions intact. If the outer regions lie on opposite sides, adding one vertex to the left odd size gives an even size. If they lie together, the opposite shore is a singleton. Neither case gives a nontrivial odd cut.

Number the layers $1,\ldots,13$. Write $a_i$ for the smaller potential and $b_i$ for the larger, breaking ties arbitrarily. Call the corresponding vertices $L_i,H_i$ or low and high within the layer. This ordering is separate from the low-point condition on the tree. The endpoints of each selected edge have potential at least $-0.5$, distance zero and slack at most $0.01$. Thus

$$
\begin{aligned}
-0.5&\le a_i\le0.505,\\
1&\le a_i+b_i\le1.01,\\
b_i&\le1.51.
\end{aligned}
$$

The distance between layers is at least $0.99$ times the index difference. Outside labels have $y\le2$.

### Force the bypasses

**Start at layer 7.** Delete that layer. By 3-connectivity some edge bypasses it between the left and right. An outside endpoint would have to cross too many cuts even with potential two. No edge between regular layers spans four steps, since $2(1.51)<4(0.99)$. Thus the endpoints lie in layers 5 through 9 and their sum is at least $1.98$. At least one has potential at least $0.99$, so its partner has potential at most $0.02$.

**Propagate to layers 5 through 9.** If $a_i\le0.12$ in this range, the low has no neighbor two or more layers away since $0.12+1.51<1.98$. It has none outside the run and no adjacent low. Minimum degree three forces both neighboring highs in addition to its mate.

The edge inequality gives $b_{i\pm1}\ge0.99-a_i$, so $a_{i\pm1}\le a_i+0.02$. At most four steps give $a_i\le0.10$ throughout layers 5 through 9, together with the adjacent-high incidences.

**Find the two long edges.** For $i=6,7$ delete the highs of layers $i,i+1$. The two remaining lows cannot cross the gap. A bypass must go from at most $i-1$ to at least $i+2$, hence exactly between those two highs since four steps are impossible. This forces $H_5H_8$ and $H_6H_9$.

Take the three lows $L_6,L_7,L_8$ with their three high neighbors each and those two extra links. Suppressing $H_5,H_9$ gives $K_{3,3}$ on the three lows and $H_6,H_7,H_8$. The two suppressed vertices are distinct internal vertices of the subdivision.

**Count the order.** Without the subdivision, at most 300 bad indices separate at most 301 runs of length at most 13. Hence $m-2\le300+301\cdot13$, so $2m\le8430$. A planar graph cannot contain this subdivision, giving the stated ceiling.

### Optional half-integral sharpening to 198

The [Cunningham–Marsh integral laminar matching dual](literature.md) gives a stronger estimate. Add a large even constant to every edge weight to force perfect cardinality. Convert each odd-set internal multiplier to half that mass on the cut and add the same half to potentials inside. Subtract half the constant at each vertex and absorb singleton cuts.

Now $y,z,\sigma$ are half-integral. Every bad index costs at least one half in (7), so at most six are bad. Thus $m-2\le6+7\cdot13$ and the order is at most **198**. This extra theorem is needed only for the sharpening. The polynomial algorithm and the Lean subdivision proof above 8430 use the rational argument.

**Scope.** The [planar search](#planar-and-reduction-checks) found witnesses of orders 10, 12 and 14. Its limits leave the largest possible order unresolved. Planar matching-covered graphs with tight cuts still have unbounded positive orders, as the flexible family in §11 shows.

## 11. Hardness attacks and the distinction for input $c$

### Why the proposed fixed-slack mechanisms fail

The fixed-slack algorithm rules out the proposed NP-hard starting points unless P equals NP. The following examples explain the limitations of those constructions.

**Triple conflicts.** In one matching-covered graph, every positive instance has bounded allowed cutwidth by §4. The individual triple conflicts are implicit. Across a cut their entire effect is captured by the vector of conditional optima in §5, regardless of the number of PMs or the intended clause family.

**Odd pieces.** At fixed score and hole count, each factor-critical column in $D$ has bounded order. The universal unpaid apex gives (3) and the actual row balance excludes five holes. Gluing them in an elementary graph is already covered by the dual argument.

**A flexible planar graph.** For $t\ge3$ the [earlier flexible family](../top_end_general/report.md) uses the path $a_1,b_1,\ldots,a_t,b_t$, chords $a_i a_{i+2}$ for $1\le i\le t-2$, $b_i a_{i+2}$ for $2\le i\le t-2$ and edges $xy,xb_t,yb_{t-1},ya_{t-1}$. Select $b_i a_{i+1}$ for $i<t$ and $xy$.

If a PM uses $xy$, the diagonal edges $a_i b_i$ are forced in decreasing index order. Otherwise $xb_t$ is forced. If $ya_{t-1}$ is used the last available consecutive shift and earlier diagonals are forced. With $yb_{t-1}$ the row count forces one $a_i a_{i+2}$, earlier diagonals, then $b_i a_{i+1}$ and all subsequent two-step shifts. This describes all PMs and covers all edges with one selected edge per PM.

Drawing the chord intervals on alternate pages by parity of $i$, nesting the shorter same-index chords, and adding $a_{t-1},y,x,b_t$ and $yb_{t-1}$ opposite the final long chord proves planarity.

**Components can cooperate.** Join two copies of the flexible graph by one bridge between designated free ends. For $h=3$ join three copies in a path, using distinct original holes in each interior copy. Take the score-one witnesses and the bridges. The two end holes remain. No PM can use a bridge by even shore parity, so the scores add to two for two copies and three for three copies.

A second construction uses a five-row core with levels $0,0,1,1,1$ against $0,0,0,1,1$. A row sees all columns of its level or lower. Connect both level-zero rows to every vertex of a flexible graph. Core columns require all rows in a PM. Select the three high-to-low core edges and route the two low rows to the two flexible holes. This has score two, with a large active component in a pocket. Sections 6–7 bound the nonlocal interactions, including in the two examples with score two. The [adversarial checks](adversarial.log) exercise both patterns.

**Disjoint padding.** The disjoint $K_2$ padding preserves a given threshold $r=n-c_0\ge1$ when $n,c_0$ both increase by the number of copies. A non-full copy supplies a one-step augmentation. The minimum $\beta_r$ increases by one per copy, so increase $b$ by the same amount. This preserves planarity and existence of a PM, but destroys connectedness and the brick and connected matching-covered promises.

**Counterexample to connected padding.** Joining the new pair by one edge can change the answer even on trees. Use $n=2c_0+1$ diagonal pairs, with links from row $i$ to column $i+1$ for $0\le i<c_0$ and from row zero to all remaining columns beyond $c_0$.

The PM is unique by triangularity. A near-PM differs along one alternating path, with no cycles by uniqueness. Its cost is the number of pairs on the corresponding directed path, and every directed path is realized by shifting its pairs. Thus $R=c_0+1=r$. The disjoint pair preserves this value. Joining the last row of the long path to the new column increases it by one. See [extensions.log](extensions.log).

### Variable $c$ is NP-complete even on bricks

**Theorem (input slack).** Given a finite simple 3-connected bicritical graph $G$ with maximum matching size $n$ and an input integer $1\le c\le n$, let $\beta_{n-c}$ be the smallest size of a matching admitting no augmentation with at most $n-c$ new edges. Deciding $\beta_{n-c}<n$ and deciding $\beta_{n-c}\le b$ for an input nonnegative integer budget $b$ are both NP-complete. Hardness holds at radius three with $c=n-3$ and, for the full decision, $b=n-1$.

**Proof.** We construct a brick from a matrix, build a witness from a square of ones, then recover such a square from any witness. The main issue is to allow arbitrary free vertices and the two new edges within the sides.

**Pad the input.** We adapt the radius-three [bipartite reduction](../matching_note.md) by adding two edges. Here $c=n-3$ grows. Start with an $a\times a$ binary matrix and $1\le p\le a$ asking for a $p\times p$ all-one submatrix (Balanced Biclique, balancing the sides by isolated vertices). Pad with two all-one rows and two all-one columns. Set $t=a+2$, $q=p+2$, $m=2t+4$ and $n=m+1$. Any solution extends using the added rows and columns. Conversely, a padded square of order $q$ retains at least $p$ original indices of each type.

**Build the graph.** Use $m$ ordinary rows and $m$ ordinary columns, first $t$ low on each side, the rest high. Keep all ordinary cross edges except low-by-low ones indexed by ones in the padded matrix. Add a row $x$ adjacent to a fixed set $Q$ of $q$ high columns and a column $y$ adjacent to a fixed set $P$ of $q$ high rows. This is the bipartite instance. For the brick add one edge inside $P$ and one inside $Q$.

**Check the brick conditions.** In the bipartite instance every nonempty row set $S$ has at least $\min(n,\lvert S\rvert+2)$ neighbors. For $x$ alone use $q\ge3$. With a low ordinary row and no high one, use $m-t=t+4$ high columns against at most $t+1$ rows. With a high row only $y$ can be missed and then $S$ avoids $P$. Thus deleting up to two rows and an equal number of columns leaves a PM by Hall. All cross edges are allowed.

After two deletions on the same side in the enlarged graph take the added edge on the opposite side and apply the two-row two-column statement. This proves bicriticality.

Deleting any two vertices leaves surviving ordinary high vertices on both sides joined to each other and to all ordinary opposite vertices, with $x,y$ attached when present. The graph is 3-connected. With $n$ vertices on each side and a PM, its matching number is $n$.

**Construct a witness.** For a YES rectangle, match its $q$ rows to $Q$ and $P$ to its $q$ columns. Match remaining lows to highs across the graph and complete high-to-high. This is possible since $m-t-q\ge t-q$. Leave $x,y$ free.

A path of cost at most three would have to go through a matched edge between $Q,P$ or an edge of the missing rectangle. The added edges cannot help, since after the first and before the last matching steps the vertices are the chosen low rows and low columns.

**Exclude both added edges from a witness.** By §1 it suffices to consider an arbitrary near-PM. If both new edges are selected, the free ends are opposite. The free row sees both ends of the selected $Q$ edge, the free column sees both ends of the selected $P$ edge, and all middle links exist. This gives cost three.

If just the $P$ edge is used there are two free columns. Both see its endpoints, giving cost two. The $Q$ case is symmetric. Thus a successful witness uses only cross edges.

**Force the holes.** Write its free ends as a row and a column. From any free ordinary row we can reach an ordinary target column in at most two steps unless we succeed sooner. Among at least $m-t$ ordinary neighbors, either one is free or one has a mate adjacent to the target, since only $t$ ordinary mates and possibly $x$ can miss it.

A free $y$ is then reachable within three via the matched ordinary column of a row in $P$ (or directly if that row is free). Reaching an ordinary matched column means ending the forward step there before reversing its match. From free $x$ an ordinary free target is reachable within three by first taking a neighbor in $Q$ and its ordinary mate, unless already successful. Direct nonmatching edges forward and matching edges back, then delete cycles to obtain simple augmentations.

**Extract the rectangle.** Only free $x,y$ remain. The mates of $Q$ cannot meet $P$, and the columns matched to $P$ cannot meet $Q$, or cost two suffices. Every edge between the $q$ mates of $Q$ and the $q$ mates of $P$ now yields a simple cost-three augmentation. Thus the entire rectangle must be missing. This proves the equivalence without prescribing the matching, holes, or colors of the holes. Removing the padding leaves the requested square. The construction has polynomial size, and §1 gives NP membership. Setting $b=n-1$ proves full hardness as well.

**Planar graphs of arbitrary deficiency.** For input $c$, full hardness already follows at $r=1$ from planar minimum maximal matching. Restrict to $n\ge2$ by handling the smaller cases directly.

## 12. Verification record

The following checks concern finite examples and implementations. The exclusion of score one for the $k=1$ strip in §9 uses a solver result. The algorithm, the analytic column bound (3), the rational subdivision theorem and the reduction do not require these experiments.

### Saved graphs

Use the labels of [brick.log](../top_end_general/brick.log). At order $2m$ the selected pairs are $(1,2),(3,4),\ldots,(2m-7,2m-6)$ and $(2m-4,2m-3),(2m-2,2m-1)$. All vectors below are **doubled**, in increasing vertex order. Unlisted masses are zero. Each shore entry gives the set, $2z$, and the number of triple-crossing PMs. All other PMs cross once.

The last two columns count vertex cuts and edge cuts of size three, respectively.

| ID | PMs | Pfaffian | Vertex | Edge |
| --- | ---: | --- | ---: | ---: |
| `6_2` | 25 | no | 9 | 4 |
| `7_2` | 28 | no | 12 | 6 |
| `8_2` | 23 | yes | 17 | 7 |

The doubled vertex potentials $2y$ are listed in the same order.

Graph `6_2` has vector $(-1,3,-1,1,1,1,1,-1,2,0,1,1)$.

Graph `7_2` has vector $(-1,1,1,0,2,0,2,1,1,-1,0,2,2,0)$.

Graph `8_2` has vector $(-2,2,0,0,2,-1,3,0,2,0,2,-1,3,-1,1,1)$.

| Graph | Shore | $2z$ | Triples |
|---|---|---:|---:|
| `6_2` | 5 6 7 | 1 | 6 |
| | 0 10 11 | 2 | 1 |
| | 5 6 7 8 9 | 1 | 9 |
| `7_2` | 0 1 2 | 1 | 3 |
| | 7 8 9 | 1 | 5 |
| | 0 1 2 3 4 | 2 | 2 |
| | 7 8 9 12 13 | 2 | 8 |
| `8_2` | 11 14 15 | 1 | 1 |
| | 0 1 2 3 4 | 1 | 5 |
| | 9 10 11 14 15 | 2 | 1 |
| | 0 1 2 3 4 5 6 | 2 | 1 |
| | 7 8 9 10 11 14 15 | 1 | 2 |

These individual optimal certificates need not be unique. The inequalities and objective are checked exactly in integers and a score-two PM exists in each graph.

Both unrestricted solvers also exclude score one. The number of PMs attaining two is respectively 10, 11 and 8. Each unit-mass triple has score zero and cannot accompany another positive-mass triple.

All three graphs are nonplanar, have a $K_{3,3}$ subdivision, and have neither a two-vertex nor a two-edge cut. Both minor searches exclude an ordinary Petersen minor in each graph.

The record in [anatomy.log](anatomy.log) gives the actual paths, all cuts, every PM in sorted order, score histograms and complete ear lists. The lists start at a single edge and add one odd ear or two vertex-disjoint odd ears per step. Intermediate graphs are matching covered with perfectly matchable complements.

The single double-ear steps are respectively $(0,11)+(3,10)$, $(1,2)+(5,6)$ and $(2,3)+(1,8,13,6)$ where a parenthesis denotes a path. The rest are single ears, some of length one.

**Pfaffian signs.** Upper-triangular Pfaffian term signs have parity equal to the number of interlacing edge pairs. Introduce one bit per edge sign and one for the common term sign. Their sum on each PM must equal that parity over $\mathbb F_2$. The incompatible equation indices are $0,1,8,9,11,12$ and $0,3,5,6,21,22$ in the first two logs (zero-based within each graph).

In the third graph, start with increasing orientation and reverse exactly the edges $(3,4)$, $(5,12)$, $(7,8)$, $(8,13)$, $(9,10)$, $(10,11)$, $(10,15)$, $(11,14)$ and $(14,15)$. Thus nonplanarity and ordinary $K_{3,3}$ minors do not settle Pfaffian status.

**Minor searches.** For either cubic target a minor model gives a subdivision by shrinking each branch set to a tree connecting its three used attachments and taking their median, allowing coincident attachments. Conversely a subdivision suffices.

The CNF gives each branch one distinct host vertex. For each target edge it requires degree one at its two branches, degree two at assigned interior vertices and zero elsewhere. Vertices have at most one role. Parity in each component forces a path between the designated ends. Discard cycles.

Both targets are vertex-transitive with the full symmetric group on the neighbors of a fixed vertex (for Petersen use the disjoint two-subsets model), validating the two ordering symmetries. Solver UNSAT is finite computational evidence, without independent proof traces.

### Reproducing the checks

The checks use Python 3.12.14, NetworkX 3.7 and python-sat 1.9.dev27 with CaDiCaL 1.9.5 and Glucose 4. [common.py](common.py) locates the earlier read-only dependencies and helpers. Run the following commands in this directory with Python 3.12 and bytecode disabled. Each driver writes its own log.

~~~text
python -B anatomy.py
python -B families.py
python -B planar.py
python -B compare.py atlas
python -B compare.py baseline
python -B compare.py large
python -B adversarial.py
python -B extensions.py
python -B breakers.py
python -B variable.py
python -B check_logs.py
~~~

### Test coverage

**Small graphs.** The file [atlas.log](atlas.log) covers all 1,253 atlas graphs with 57,978 matchings and 3,528 valid graph/parameter checks using independent simple paths. The raw drop test disables the shortcut. The atlas has $n\le3$, so its $c=3$ slice is radius zero. Another 142 full-value checks on 24 seeded graphs include larger $n$ and nontrivial small-kernel cases.

**Baseline and larger cases.** The file [baseline.log](baseline.log) contains 190 two-engine checks with 141 YES. All inherited 18 flexible, 25 in-domain targeted, 90 seeded and 45 archived probe cases are included at $c=3$. Four positive brick records are checked at $c=2,3,4$.

The file [large.log](large.log) has 43 additional checks with 25 YES on the strip, lifts, sharp witnesses, covered and deficient cases, wheels and ladder-clique graphs through order 56.

An $r$-rung ladder has Fibonacci-many PMs by conditioning on the first rung. A single link to an even clique is forbidden. This exercises exponential PM families without listing them.

**Simultaneous components.** The file [adversarial.log](adversarial.log) has 73 unrestricted comparisons with 53 YES. The separate direct tests call the simultaneous planner with two and three components, obligatory contacts and special holes. Seeded and odd mixtures exercise the decomposition with the shortcut off. The instrumented chain tests use smaller step bounds to force nontrivial vectors, including negative trials at score one.

The file [extensions.log](extensions.log) adds seven comparisons with three YES, both-engine exact local $p$-hole tests for 1, 3 and 5, and successive transitions on strips with 4, 8, 14 interior layers. At 14 layers there were 15 stored states and 21 multi-edge crossing indices processed.

The smaller artificial limits in these tests have no role in the proof. Full runs use the theorem's loose bounds.

### What the 313 comparisons establish

The four logs for the baseline, large, adversarial and extension cases contain **313 unrestricted comparisons**, with **222 YES** and **91 NO**. The count includes repeated graphs and different parameter choices.

The solver in [compare.py](compare.py) has one variable per edge and hole, one exact choice at each vertex, and the exact number of holes. Each offending maximum matching from an integer weighted matching call adds its at-most-$h$ constraint. Each iteration eliminates its model. UNSAT excludes every witness and success is checked by a global optimum. For disjoint cliques every partial matching extends and a single total bound suffices.

The two SAT engines share the matching separation oracle. Independent small-path, explicit-PM and certificate checks cover different failure modes. No enumeration of all PMs occurs in the solver.

### Planar and reduction checks

**Planar searches.** The file [planar.log](planar.log) uses prescribed normal form only for graph generation. Positive graphs receive separate unrestricted tests. It records planar brick witnesses of orders 10, 12 and 14 with maximum degree four. The searches at 16, 18, 20 and 22 reached their model limits. Those limits give no exclusion and leave a large gap to both ceilings. The earlier unbounded flexible family was also tested.

The record in [anatomy.log](anatomy.log) is a finite exhaustive diagnostic, including PM lists. The checks in [families.log](families.log) use vertex connectivity and all pair deletions.

**Variable slack.** The file [variable.log](variable.log) contains 90 unrestricted computations (46 YES and 44 NO) on the bipartite and brick reductions, including zero, one, diagonal and seeded matrices and smallest, intermediate and full target sizes.

The program [variable.py](variable.py) uses the equivalent exact cost-three test. A reach bit means an exposed vertex sees the partner of the bit's vertex. Each exposed vertex has exactly its degree in such reachable vertices when no adjacent holes exist.

An edge from a reachable vertex to the other hole gives cost two. An edge between the two reached sets gives cost three when the two matched edges differ, or cost two if they coincide. Conversely every short augmentation violates one of these tests. All holes and edges are variable. Every positive model also passes the global weighted score test.

### Direct searches and projected tests

**Degree seven.** The file [breakers.log](breakers.log) separates direct graph synthesis from projected impossibility checks. For degree seven choose seven exits in the graph after deleting the exposed vertex. Fix the near-PM there up to relabeling. The second hole cannot be an exit at these sizes, since it would copy the whole near-PM. Classify the seven exits by whole matched pairs and singles. Require a PM after every designated exit deletion and separate all overlap violations. Both engines exhaust every pattern at 9, 11 and 13 remaining vertices.

**Factor-critical columns.** Direct searches for violations at orders 7, 17 and 27 exhausted the order-7 case. At orders **17 and 27 both engines reached the 40-model limit**. Neither limit excludes any counterexample. The analytic proof of (3) is essential.

**Graph-level assignments.** Independent graph-level assignment searches require a graph containing the marked partial diagonal, a PM certificate for every row-column deletion and a Hall obstruction after deleting each triple of marked pairs. For propagation they also forbid all completing permutations on the residual squares (order at most six).

Simultaneously permuting the marked indices allows sorting their incidences to the missing rows and columns. These tests impose no potential constraints.

Both engines return SAT at one missing pair and order five per side and at two missing pairs and order eight per side, and UNSAT at six and nine respectively.

The positive graph models are also checked with both unrestricted overlap solvers, adding the edge between the two unmatched rows in the two-missing case. These auxiliary searches are separate from the 313 comparison cases.

**Projected assignments.** Projected assignment tests relax to just the integral potentials and a marked partial diagonal. At one and two missing pairs the boundaries 5 and 8 are feasible and 6 and 9 are UNSAT.

**Half-integral window.** A separate 13-layer half-integral window CNF has a model without the obstruction ban and is UNSAT when the specified subdivisions are forbidden. It enforces local minimum degrees and the two bypass requirements, and leaves the ends unconstrained.

**Arithmetic checks.** The remaining projected cardinality and arithmetic checks cover the exposure slots, cone charges, deficit count, low-point span, class-side count, one-pair restriction and conservative region/interface arithmetic. They check consequences of stated bounds. In particular the density count relaxes the individual contributions in (5) independently and tests whether their sum can exceed 726 labels at $h=2$. These checks cannot establish the dual, path, or localization lemmas.

The script [check_logs.py](check_logs.py) checks saved outcomes with assertions enabled. There are no independently certified SAT proof files.

## 13. Lean 4 formalization

**Decision theorem.** For a finite simple edge set $G$ with endpoints contained in a finite vertex set $X$, let $n=\nu(G)$. For every natural $c\ge1$, [`C3.betaViaBoundedGeneral`](lean/GlobalDecision.lean#L78) proves that $\beta_{n-c}<n$ is equivalent to `dropTest G X c` and that, for every natural $b$, $\beta_{n-c}\le b$ is equivalent to `budgetTest G X c b`. Deficiency is arbitrary. Lean uses natural subtraction. The report also assumes $c\le n$.

The [proof guide](lean/README.md) maps the sections to declarations. Its variant of §7 fixes edges leaving unions of active components with eligible pockets, assigns vertices in exactly one such union to its cell and leaves overlaps to the forbidden-edge remainder.

**Rational ceiling.** [`C3.brickSubdivision`](lean/Subdivision.lean#L94) assumes a simple graph on $X$ with all endpoints in $X$, 3-connectivity, bicriticality, more than 8430 vertices and a matching covering all but two vertices with score at most two. It constructs the $K_{3,3}$ subdivision of §10. The geometric implication for planar graphs and the optional half-integral sharpening to 198 are outside this declaration.

**Reduction.** For an $a\times a$ Boolean matrix and $1\le p\le a$, [`C3.brickReductionIff`](lean/BrickReduction.lean#L23) proves brick status, the stated matching number $n$, and equivalence of an all-ones square of order $p$ with each decision at $c=n-3$, hence radius three. The full budget is $n-1$.

The running-time analysis and the NP-completeness of Balanced Biclique are external. The Lean proofs are independent of the Python and SAT experiments. They do not certify the implementation or the solver logs.
