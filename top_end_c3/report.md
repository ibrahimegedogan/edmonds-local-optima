# The top end on general graphs

## 1. Result

**Theorem.** For every fixed integer $c\ge1$, both the strict drop and the full minimum-size decision at radius $\nu(G)-c$ are in deterministic polynomial time on finite simple graphs. This includes arbitrary deficiency. The exponent in the algorithm below depends on $c$. The proof gives an XP bound, with no FPT claim for general graphs.

**Structural results at $c=3$.** Bricks have unbounded positive orders, even with a unit-mass dual chain of unbounded length. Planar positive bricks have bounded order. Every positive elementary instance has a chain of bounded differences and bounded allowed edge boundaries. The cuts in that chain are closed under the unknown witness. They need not be tight. The sharp deletion-class and port bound is eight, the sharp exposed allowed degree is six, and the sharp local order of a factor-critical column with $p$ holes and internal score at most two is $5p$. In an actual Gallai–Edmonds deficient column $p\le3$, so the order bound is **15**, attained already at deficiency one.

These are research proofs. They have been tested as described below and have not been formalized or independently refereed. Sections 2–8 prove the algorithm, §§9–10 give the structural examples and planar obstruction, and §11 treats hardness. [Literature](literature.md) gives sources and distinguishes neighboring questions. The starting definitions and several basic lemmas follow the [earlier note](../top_end_general/report.md). Proofs needed here are included. Classical background consists of finite LP duality, ordinary polynomial-time weighted matching, elementary graph theory and, for the hardness statement, NP-completeness of Balanced Biclique. We use the standard equivalent description of a brick as a 3-connected bicritical graph. The planar argument also uses the absence of a nontrivial tight cut in a brick.

| Promise | Fixed $c=3$, drop / full | Every fixed $c\ge4$, drop / full | Input $c$, drop / full |
|---|---|---|---|
| General, arbitrary deficiency | P / P | P / P | NP-complete / NP-complete |
| Has a PM, forbidden edges permitted | P / P | P / P | NP-complete / NP-complete |
| Matching covered | P / P | P / P | NP-complete / NP-complete |
| Bricks | P / P, unbounded YES orders | P / P, unbounded YES orders | NP-complete / NP-complete |
| Planar, arbitrary deficiency | P / P | P / P | unresolved here / NP-complete |
| Planar with a PM, or planar matching covered | P / P | P / P | unresolved here / unresolved here |
| Planar bricks | P / P, bounded YES orders | P / P | unresolved here / unresolved here |

Unresolved entries are in NP. A size budget $b$ is part of the full decision. The table makes no claim that the planar brick ceiling at three is sharp or persists at four. Graphs are simple, with parallel edge identities temporarily permitted under contraction.

### Conventions and reduction

Let $N=|V|$, $n=\nu(G)$, $d=N-2n$, $r=n-c$, $h=c-1$, with $1\le c\le n$. The cost of a simple augmenting path is its number of new edges. Its minimum $\ell(M)$ is infinite for a maximum matching. Write $\beta_r=\min\{|M|:\ell(M)>r\}$ and $R=\max_{|M|=n-1}\ell(M)$. A drop means $\beta_r<n$. A perfect matching is a PM. A real edge is *allowed* if some maximum matching contains it. Other real edges are *forbidden*, and remain selectable.

If $|M|=n-q$, comparison with a maximum matching by symmetric difference gives at least $q$ disjoint augmenting paths, so $q\ell(M)\le n$ for $q>0$. Two successive shortest augmentations of costs $a,b$ give two disjoint augmenting components relative to the first matching, using at most $a+b$ new edges in total. Thus $b\ge a$. Iterating shows that a drop always has a witness of size $n-1$. For such $W$ a shortest flip yields a maximum matching, and each maximum matching supplies an augmenting component. Hence
\[
 \ell(W)=n-\tau(W),\qquad \tau(W)=\max_{F\ {\rm maximum}} |F\cap W|.
\]
This proves all three equivalences in the question. If $n\ge2c-1$, the only values are $n-1$ and $n$. For $c=3$ the smaller cases are $n=3$ (value zero) and $n=4$ (radius one, find the smallest maximal matching by the kernel below). At any radius NP verification is polynomial. For nonmaximum $M$, minimize $|F\setminus M|$ over matchings of size $|M|+1$ by adjoining $N-2(|M|+1)$ independent universal-to-real dummies and optimizing a PM. The same flip and component argument gives exactly $\ell(M)$.

Equal open neighborhoods define independent twin classes. For neighborhood $L$ retain at most $|L|+2$ copies. At most $|L|$ are matched, and any simple augmentation uses at most two other copies. Relabeling preserves the matching and shortest cost in both directions. For $n<2c-1$, endpoints of a maximum matching form a cover of size $2n$. Outside it there are at most $2^{2n}$ types of degree at most $2n$, so capping these degrees permits exhaustive bounded-size path tests for the full answer.

For the large case cap only classes of degree at most $2h+2$. After capping each remaining neighborhood of that degree has multiplicity at most its current size plus two. Equality of neighborhoods after capping implies equality before, since every lost class has a retained representative. If degree decreased, a deleted neighbor's retained class alone has at least as many members as the entire neighboring class. Suppose $n\ge h+2$ and a witness survives. Number a shortest augmenting path $0,\ldots,2j-1$ with $j\ge n-h$. The other $d$ exposed vertices cannot see an exposed vertex. A neighbor at position $2i$ or $2i+1$ gives an augmentation with respectively $i+1$ or $j-i$ new edges, by continuing to the appropriate end. Each parity permits at most $j-(n-h)+1$ positions. Including $2(n-j)$ off-path matched vertices, all their neighbors lie in a common set of size at most $2h+2$. Thus
\[
 d\le (2h+4)2^{2h+2}.
\]
From now on $d$ refers to the capped graph. The radius-zero case is immediate. At $h=0$ simply test for $n-1$ disjoint forbidden edges.

## 2. Elementary structure and sharp bounds

We give background details to specify exactly where forbidden edges are retained. A graph $K$ with a PM is *elementary* if its allowed spanning graph $H$ is connected. Matching covered means connected with every edge allowed. An odd cut is *tight* if every PM crosses it once, and nontrivial if both shores have at least three vertices.

### Deficiency and exposure

For any graph the deficiency is $\max_X(o(G-X)-|X|)$, where $o$ counts odd components. The matching lower bound is immediate. For equality take a maximizing set of greatest size. All remaining components are odd, since moving a vertex of an even component to the set would preserve or increase the expression. Each odd component $Q$ is factor-critical, meaning $Q-x$ has a PM for every $x$. Otherwise apply induction to $Q-x$ to find $Y$ leaving at least $|Y|+2$ odd components there by parity. Adding $Y$ and $x$ to the maximizing set contradicts maximality. The empty graph starts the induction. Every subset of rows $X$ sees at least its size in components, by removing that subset from $X$. Hall's theorem assigns all rows to distinct columns (components). Complete by factor-criticality.

Start at unused columns of an assignment and follow nonassignment links to rows and assignment links to columns. Reached columns can be made unused by a path flip. All maximum matchings must attain the component lower bound, so every row takes a distinct column. Unreached rows see no reached column and exhaust all unreached columns. Therefore the reached columns form exactly the exposable vertices $D$, the reached rows are $B=N(D)\setminus D$, and the rest $C$ has a PM. There are $|B|+d$ components of $D$. Every nonempty subset of $B$ sees strictly more columns than its size, since a search path first entering it uses a column outside its assigned columns. Hall now permits forcing any one row contact, or avoiding any single column. Every internal edge $xy$ of a factor-critical column occurs in a near-PM. In a PM missing $x$, replace the edge at $y$ by $xy$.

**Exposure lemma.** If $M$ leaves just $z$ in a graph of order $2m+1$, at most $2(h+1)$ exposable $x$ have maximum overlap with $M$ in a PM after deleting $x$ at most $h$.

In a factor-critical graph start with $\{z\}$ closed under mates. Grow by an odd ear with $p$ new matched pairs. Indeed choose a boundary edge to a new $x$ and compare $M$ to a PM missing $x$. The even alternating path from $z$ to $x$ ends with a matched edge. After its last old vertex the suffix consists of whole pairs. Close it back to the old set by the boundary edge. Endpoints may coincide. If $a$ pairs were previously processed, every old vertex can be exposed within the old set at a cost of at most $a$ lost pairs. Entering the ear from either end exposes two new vertices at each cost at most $a+i$, $1\le i\le p$, via the even positions from the respective ends. This inductively gives upper bounds $0,1,1,\ldots,m,m$ on pairs lost.

In a general graph use the preceding assignment with $M$ and the unique unused column as root. Process the reached columns in search order. The root uses the ear argument. A subsequent column with $p$ pairs has a new assigned row. A search path flip can expose its old contact by changing at most the $a$ previously processed pairs and the new row edge. Earlier columns can be rematched after deleting each new contact. Ear growth inside gives costs bounded by $a+1,a+2,a+2,\ldots,a+p+1,a+p+1$. Unexposable rows and the even remainder need no slots. Thus at most two slots per positive cost and one at zero suffice. Only slots at least $m-h$ qualify. This proves the lemma.

### Deletion classes

For an elementary $K$, two vertices belong to the same class if equal or their joint deletion leaves no PM **in $K$**. Apply the preceding decomposition to $K-u$. The even remainder is empty, since a PM of $K$ restricts to a maximum matching and the remainder has no allowed edges leaving it, even to $u$. The class of $u$ is $A=\{u\}\cup B$. Its deletion leaves $a=|A|$ odd factor-critical columns. Two rows cannot be deleted together by counting columns. Repeating at each vertex proves transitivity. For a non-elementary PM graph the same argument works within the allowed component containing $u$, since that component avoids the even remainder. Adding any edges in the row set simultaneously preserves all PMs, by the same column count.

Project PMs to assignments of $A$ onto the columns. This is a connected balanced bipartite graph with strict surplus on every proper nonempty row subset. Indeed the projected allowed graph is connected and covered, and equality would isolate a balanced block. Every row-column contact, even one outside the initial projection, extends by Hall and factor-criticality. Edges within $A$ are forbidden and each column cut is tight.

Let $W$ expose $u,v$ in $K$ and have score at most $h$. Write $e$ for the number of holes in $A$, $f$ for selected row-row edges, and $p_i$ for contacts plus holes in column $i$. Each $p_i$ is positive odd, with
\[
     \sum p_i=a+2-2(e+f).
\]
Consequently $e+f\le1$ and at most one column has $p_i=3$, all others having one. A column with one selected contact and $p_i=1$ has size at most $2h-1$, since fixing that contact permits copying all internal selected edges.

Mark projected pairs with a selected contact. A maximum-weight assignment of these indicator weights has score $s\le h$, since distinct assigned contacts can be realized together. Number it diagonally. Contract diagonal pairs and use arc weights $w_{ij}-w_{jj}$. The digraph is strongly connected (each arc is on a cycle and the projection is connected), with no positive cycle. Maximum walk weights $p_i'$ starting at each index, including empty walks, give integral potentials $p_i'+q_j\ge w_{ij}$ for $q_j=w_{jj}-p_j'$, of total $s$. A simple path between any two indices has weight at least $-s$. Shift to $0\le p_i'\le s$, so $q_j\ge-s$. A marked partial assignment missing $k$ rows and columns has at most $(k+1)s$ edges. There are at least $a-2$ marks with distinct rows and columns, even if three contacts meet one column. If $e=1$ there are $a-1$. We have proved
\[
 a\le3h+2,\qquad e=1\Longrightarrow a\le2h+1,\qquad
 \deg_H(u),\deg_H(v)\le2(h+1).
\]
The degree assertion applies the exposure lemma directly to $W$ on $K-u$ and $K-v$, counting distinct neighbors.

**Equality at two.** Use eight rows at levels $0,0,1,1,1,2,2,2$ and eight columns at levels $0,0,0,1,1,1,2,2$. Include all pairs with row level at least column level. Strict surplus follows by inspecting the largest row level. Select three level-one rows to the level-zero columns and three level-two rows to the level-one columns. Join the two level-zero rows by a forbidden selected edge. The last two columns are holes. The total level difference of any assignment is two, bounding the score. The rows constitute an eight-element class. For eight actual ports replace that row pair by two contacts to a new isolated pair accessible from every row. Both contacts are forbidden because the columns need all rows. The pocket has eight ports. For exposed degree six take $K_8-uv$ and match the six remaining vertices. No PM can take all three. For a hole class of five use levels $0,1,1,2,2$ versus $0,0,1,1,2$, selecting four one-level steps and leaving the first row and last column. All these level constructions have strict surplus by the same check.


## 3. Dual tree and the sharp odd-column theorem

For any nonnegative weights on a graph with a PM there are unrestricted $y_i$ and a laminar family of nontrivial odd shores of masses $z_S>0$ such that
\[
 y_i+y_j\ge w_{ij}+d_z(i,j),\quad
 d_z(i,j)=\sum_{S\text{ separating }i,j}z_S,\quad
 \sum_i y_i-\sum_S z_S=\tau=\max_{F\ {\rm PM}} w(F).
\]
Here is a derivation. In the polytope $x\ge0$ with vertex sums one and odd cut sums at least one, a point tight on a nontrivial odd cut projects to feasible points after either shore is contracted. Each odd cut lifts, since the contracted shore is odd. By induction on order the projections are mixtures of PMs. Couple them conditional on the common unique crossing edge with probabilities $x_e$ and splice. In the absence of such tight cuts, at an extreme point only nonnegativity and vertex sums need be considered. A degree-one support vertex forces an isolated unit edge. Other connected support components have minimum degree two. More edges than vertices give a nonzero kernel vector of the unsigned incidence matrix, as does an even cycle if the counts agree. Small perturbations in both directions contradict extremality. An odd cycle component violates its cut. This proves integrality and LP duality gives the display.

Orient cuts away from a root. Minimize $\sum z_S |S|(|V|-|S|)$ among optima. For crossing shores subtract their common minimum mass and add it to intersection and union for odd intersection, or to the two differences otherwise. The new cut indicators have no larger sum on any pair. Singleton cuts are absorbed by subtracting their mass from their singleton's potential. The secondary objective decreases by at least twice the moved mass times the product of the sizes of the differences, or of the intersection and exterior, respectively. This proves laminarity. Complements giving the same split may be merged.

With $\sigma_{ij}=y_i+y_j-d_z(i,j)-w_{ij}$, summation gives for **every** PM
\[
 \tau-w(F)=\sum_{ij\in F}\sigma_{ij}+
 \sum_S z_S(|F\cap\delta S|-1).                                    \tag{1}
\]
An optimal PM has tight edges and crosses each positive cut once. At $\tau\le2$, mass above one forces tightness. Mass strictly above one half permits only one or three crossings, and no two such cuts can both be tripled. A mass-one triple requires score zero. At mass exactly one half five crossings are not excluded by (1).

If deleting $i,j$ leaves a PM, sum over it. Every odd cut not separating the deleted vertices must still be crossed. This gives
\[
 y_i+y_j\le\tau+d_z(i,j).                                        \tag{2}
\]
Realize $d_z$ on the inclusion tree of positive shores and the full set, assigning each edge its shore mass and each vertex label to its smallest containing node. Multiple labels can coincide. For any point $t$ write $b_i(t)=y_i-d_z(i,t)$. For deletable pairs $b_i(t)+b_j(t)\le h$ if $\tau\le h$. For an edge whose tree path passes through $t$, including an endpoint, the sum is at least $w_{ij}$.

**Key observation.** At a point with some $b_x(t)>h$, all vertices outside the deletion class of $x$ have strictly negative adjusted potential. Consequently every edge routed through that point meets the class. This includes forbidden edges when the dual is taken on the entire elementary graph. Call a point *low* if all adjusted potentials are at most $h$. The threshold here is $h$, not $h/2$.

In a bicritical graph of order at least four, every point is low. Indeed all classes are singletons, and deleting one vertex leaves a connected factor-critical graph. No nontrivial cut can be covered by one vertex. This covers every point incident to a tree edge via its cut, including nodes. With a one-node tree a star cannot have a PM of size two. Also $y_i\ge-h/2$ in a bicritical graph, and $y_i\ge(1-h)/2$ at an endpoint of a unit edge. Take two neighbors, including the specified neighbor when appropriate, use (2) on them and the triangle inequality in the two incident inequalities. A bicritical graph of this order has at least two neighbors per vertex.

### Factor-critical columns, all fixed scores

Let $Q$ be factor-critical and $L$ an internal matching with $p$ uncovered vertices $T$. If every near-PM of $Q$ scores at most $h$ on $L$, then
\[
                  |L|\le ph,\qquad |Q|\le p(2h+1).             \tag{3}
\]
Adjoin a universal apex $a$ with unpaid edges and weight exactly $L$ by one. The cone is bicritical. Delete the apex and one vertex by factor-criticality. For two ordinary deletions start with a PM missing the first and give the second's mate to the apex. The one-vertex $Q$ case is immediate. Thus $y_a\le h$. If $t_S=|L\cap\delta S|$, summing the inequalities gives
\[
 |L|\le \tau-y_a-\sum_{x\in T}y_x+\sum_S z_S(1-t_S).
\]
Orient away from $a$. Every positive contribution has $t_S=0$ and contains an odd number of holes. Its mass is covered by $\sum_{x\in T}d_z(a,x)\le p y_a+\sum_{x\in T}y_x$. Thus $|L|\le\tau+(p-1)y_a\le ph$.

**Sharpness for every odd $p$ and $h\ge1$.** Make $p$ arms, each starting with a terminal followed by $h$ successive disjoint selected pairs. Join consecutive levels completely, beginning with the terminal to the first pair. Make all last pairs together a clique. After deleting any one vertex, on each untouched arm propagate a single unmatched vertex from the terminal through each level, leaving one at the last level. On the damaged arm stop at the deletion, matching into the surviving member of that level, then use whole pairs thereafter. If the terminal was deleted use all its pairs. Pair the even number of leftovers in the clique. Conversely any untouched arm must propagate one vertex at each step and cannot use a selected pair. Only the arm of the deleted vertex can score. Deleting its terminal attains $h$. For $p=1,3,5$ the orders at two are $5,15,25$. For $p=5$ this is a local statement.

### Actual deficient region

Complete $G$ by $d$ independent dummies adjacent to all real vertices, obtaining $P$. PMs restrict exactly to maximum matchings, and a witness extends covering all dummies with two real holes. Only real edges score. If $d>0$, the deficient allowed component consists of $B,D$ and the dummies, by the assignment properties in §2. Other allowed components lie in $C$. Each dummy can meet any vertex of any column of $D$, so all near-PMs of each column are tested.

There are $k=b+d$ columns for $b=|B|$, with the $b$ rows and $d$ dummies. All contacts into a column come from these rows. If $l$ rows go to $C$, $e$ are holes, $f$ row pairs are selected and $o$ holes lie in $D$, then
\[
 \sum p_i=k-l-e-2f+o\le k+2.
\]
Thus $p_i=1$ except possibly one three. In particular five cannot arise in the actual region. At least $b-2$ distinct real contacts remain after dropping repeated columns. Indeed $l+e+2f\le o\le2$, and the possibility of two repetitions requires $l+e+2f=0$. The assignment graph with dummies is connected covered. Mark the selected real contacts. Its optimal score is at most $h$. Keeping $t\ge b-2$ distinct marks and using the §2 potential estimate directly would give $t\le h+(k-t)h$. Hence
\[
                   b\le 2+(d+3)h.                              \tag{4}
\]
A stronger bound useful for the implementation follows from **universal dummy rows**. Normalize the assignment potentials so the minimum row potential is zero. For each dummy $j$ and every column $i$, $q_i\ge-p'_j$. Pair the missing columns arbitrarily with the missing rows of the partial assignment. Every missing dummy contributes a nonnegative sum with its partner. At most two missing real rows contribute at worst $-h$ each. Thus $t\le3h$, giving $b\le3h+2$, even stronger than the code's $d+3h+2$. The code's order cutoff $30h+3$ is also conservative by (3). This part has bounded real order after capping. The $p=3$ construction by itself is an actual drop with $d=1$ and internal order $6h+3$.

## 4. A bounded-width chain inside an elementary graph

Let $K$ have order $2m$, allowed graph $H$ connected, and a witness $W$ with two holes and score at most $h\ge1$. Weight **all** $W$ edges, including forbidden ones. Say a cut is closed when no $W$ edge crosses. A split is a closed nontrivial tight odd cut. Put
\[
 B_0=(3h+2)(2h+2),\qquad L=20(B_0+2)(h+1),\qquad
 D_0=L^2+2(2h+2)^2.
\]
We prove a nested chain from the empty set to $V(K)$ with differences of size at most $L$, intermediate shores closed and separating the holes, and at most $D_0$ **allowed** crossing edges in the original simple graph. At $h=2$ these deliberately loose constants are $48,3000,9000072$. The proof does not enumerate dual solutions.

### 4.1 Split-free pieces

Assume first no split, and order greater than $2B_0$. For every deletion class $A$, one component of $K-A$ contains all but at most $B_0$ vertices of $K$. For a singleton class this follows from factor-criticality. Otherwise every column with $p_i=1$ and a contact has size at most $2h-1$. A column with one hole and no contact must be a singleton, since its tight cut would be a split (the complement has at least three vertices). Only the single $p_i=3$ column can be larger. The claim follows by $a\le3h+2$ and the order assumption. Call this the large column for $A$.

Use the dual tree of §3. The edge interiors represent actual cuts. At a point that is not low, the large column of its high class lies wholly on one side, because it is connected by edges avoiding that class. At a node none of its labels can lie at the point, since its internal edges would traverse the point. In particular a centroid node, with every branch carrying at most half the labels, is low. Such a node exists by moving into an overweight branch until none remains.

A closed positive cut separates the holes by parity. These cuts lie on the path between the two labels. Each has mass at most $h/2$ by (1) and absence of a split. Call such a cut *deep* if both shores have more than $B_0$ labels. Its midpoint is low by the large-column observation. At most $2B_0$ other closed positive cuts occur, by strict nesting from either end. Distinct cuts here are distinct bipartitions, since duplicate masses were merged.

**Trimming the two ends.** At a hole label that is not low, follow its path to the centroid up to the first low point. This exists by continuity. Cut off the incident direction toward the hole there, excluding the low point itself. The removed labels number at most $B_0$. Indeed on the last open edge portion before that point the cut is covered by one class and its large column has more than half the labels. It lies on the centroid side. If the first low point is a node, take only the incident branch just traversed. For the two holes the removed subtrees are nested or disjoint when rooted at the centroid. Keep just maximal removals. No deep midpoint is lost. The surviving holes are low at their own positions, so $y_u\ge-h$ there by any incident inequality and the upper bound on the neighbor's adjusted potential.

### 4.2 Counting labels in a portion of the tree

Take the remaining tree or a portion between two deep midpoints, allowing either end unbounded within the remaining tree. That is, intersect with the chosen inward half-trees. There are at most four boundary directions, two from trimming and two from deep cuts. Every boundary point is low. A cut at a node means a cut of the specified incident edge at its limit, leaving the node labels inside. Choose an optimal PM $F$. It has exactly one crossing in each such boundary direction.

Here are the details of the local count, to avoid a possible pitfall with paths passing through the portion from outside to outside. Clip every tree path of an edge of $F$ or $W$ to this portion. Include paths with an inside endpoint or traversing the portion between distinct removed directions, including zero lengths at a node. Ignore paths wholly in one removed direction. Give an inside endpoint its $y$ and an outside endpoint $x$ the value $b_x(t)$ at its entry point. The sum of the two endpoint values is the edge weight plus the clipped length plus its original slack, by subtraction of the two outside lengths. For $F$ equality holds without slack. Subtract the two sums. Inside labels cancel except for holes, and at most two surviving holes cost $2h$ in all. The outside $F$ endpoints have adjusted value at least $-h$ since the other endpoint adjusted at the same point is at most $h$ and their sum is nonnegative. There are at most four such endpoints. The outside $W$ endpoints have value at most $h$ and number at most $2B_0$, by the sizes of the trims and closedness of the other boundary cuts. The weight of the retained $F$ edges is at most $h$.

Every tree edge portion of positive length is traversed exactly once by $F$, and by $W$ with its original crossing multiplicity. Therefore the excess length for $F$ is at most the length of the closed cut portions. If $Z$ denotes the total length from deep cuts in the portion, the number of $W$ edges counted is at most
\[
 h+2h+4h+2B_0h+B_0h+Z.                                        \tag{5}
\]
The penultimate term bounds all shallow closed mass. Each inside label other than a hole is accounted for. Thus twice (5), plus two and even adding back the $2B_0$ trimmed labels, bounds the number of original labels in the corresponding interval. In particular it is at most $L$ whenever $Z\le 6h$. This uses neither a lower bound on nonzero mass nor a bound on the number of off-path blossoms.

Take all deep midpoints in order. Between consecutive ones, or up to an end, $Z\le h$ (zero when none exist). This proves the difference bound. For a given deep midpoint $t$, any edge passing through it has both labels in a bounded interval. If its path goes through two low points $s,t$, with the endpoints on the two outer sides, the adjusted values of the respective endpoints at the nearer points are each at most $h$. Their sum is at least $d_z(s,t)$ by the edge inequality. Thus their distance is at most $2h$. In each direction on the hole path take the first deep midpoint more than $2h$ away from $t$, or the end if none. No crossing edge at $t$ can reach beyond either chosen midpoint. In each direction the intervening deep mass is at most $2h+h$, allowing for the last midpoint and the two half edges. This gives $Z\le6h$, so all crossing endpoints together occupy at most $L$ labels. For small initial order use the single undivided piece. This finishes the split-free assertion.

### 4.3 Restoring splits

Recursively contract the opposite shore of any split to an exposed marker in each child. Retain all internal edges and only allowed crossing edges, with their identities. Every PM of a child lifts by completing the opposite side at the chosen edge, since it is allowed. Conversely every PM projects. The contracted allowed graph is connected. The internal $W$ is a near-PM with the marker and one original local hole exposed, with score at most $h$. Any closed cut separating the child holes lifts to a closed cut separating the parent holes. A tight one stays tight under lifting.

Every lifted split in the original graph has at most $(2h+2)^2$ allowed edges. Apply the degree bound of §2 at the marker after contracting either shore of **that original cut**, then use simplicity. Splits decrease both child orders. They order the pieces linearly by the two holes, since each child inherits one hole and a marker. At any stage there are at most two markers in a piece, since all markers are holes. The outside sets they represent are end intervals bounded by already lifted splits. Give the terminal pieces their split-free chains. Each new intermediate cut lifts. Its original ordinary-to-ordinary crossings number at most $L^2$, and all other crossings use at least one of the two old interfaces. Parallel edges incident to markers are thus charged to the old interfaces, without assuming the contractions simple. Adjacent differences lose any artificial labels. Concatenating in order, deleting duplicate shores if needed, proves the assertion.

**Consequence.** The allowed graph of an elementary positive instance has bounded cutwidth for fixed $h$. In the chain order, cuts partway through one difference have at most $2D_0+L^2$ crossing edges. Keeping earlier endpoints of crossing edges plus the next vertex gives a path decomposition of bounded width. In particular this applies to bricks and matching-covered graphs. Arbitrary forbidden networks in an input with many allowed components need not have bounded treewidth. The proof bounds the graph that carries the PM tests in each large active component.


## 5. Computing on the chain

For an elementary piece we allow a subgraph of selectable edges, two prescribed holes, and unit rewards on specified selectable edges with a lower target. The PM test always uses $H$. The structural theorem uses the elementary supergraph $K$ containing the selectable edges, even when the selectable subgraph is much smaller.

Search nested extensions of at most $L$ labels from the empty set. Intermediate shores are odd, contain the first hole, exclude the second, and have allowed boundary size at most $D_0$. Pair all nonholes of the difference using selectable edges inside the difference. Only the witness must close these cuts. Discard a prefix scoring more than $h$ against a global PM, by weighted matching. On a shore $S$ use indices
\[
 \mathcal I(S)=\{F\cap\delta_H S:F\text{ a PM}\}.
\]
There are at most $2^{D_0}$ indices. To test a proposed exact crossing set, require it disjoint, delete its endpoints and require PMs on both remaining shores. Branching on including or excluding each boundary edge with residual matching tests also lists exactly these indices.

For a selected prefix, store for each index the maximum prefix score on the interior after removing the corresponding endpoints. All such interiors splice to every compatible exterior. In particular two prefixes with the same vector give the same maximum total score for **each** fixed future selection, including any further conditioning on outer crossing sets. For nested shores, such conditioning depends only on the old crossing set and exterior. Thus at equal vector and shore keep a representative with greatest reward. The implementation recomputes the vector from the representative by weighted matching. It does not assume that two edges co-occurring with different old crossings can be combined. The vector is the reason that triples and larger simultaneous conflicts cause no gap. At the final shore test the reward. Soundness follows from the global score tests and completeness from §4, followed by replacement at equal states.

The number of possible shores is polynomial for fixed $h$. On a fixed spanning tree of $H$, the membership of one vertex and the at most $D_0$ tree edges changing sides determine the shore. There are at most $(h+1)^{2^{D_0}}$ vectors per shore. Even a depth-first implementation revisits a state successfully at most $N+1$ times by strict integral reward improvement. The empty shore starts once. Each visit tries $O_h((N+1)^L)$ differences with bounded local pairing cost. If all remaining labels fit in one difference, taking the last step directly is exhaustive. A deliberately loose bound per call with cubic matching is $O_h((N+1)^{D_0+L+10})$. These enormous exponents describe a complexity algorithm, not a practical worst-case estimate.

## 6. Localizing an active allowed component

We now give the whole-graph argument. It matters here that several components may be active. Use $P$ from §3. Call dummy edges and forbidden real edges free. All PM choices on distinct allowed components are independent, since every PM is their union and every such union is a PM. A component containing a selected paid edge (a real allowed edge) contributes at least one. Thus at most $h$ components carry paid edges. The deficient component has bounded order by §§1–3.

Fix an ordinary component $J$ containing **more than $h$ selected paid edges**. Collapse it to one vertex $r$ with the union of its outside neighbors, forming $R$. Exposing $r$ leaves a PM. Take the factor-critical column $D_r$ of its exposable set containing $r$. Put $U=J\cup(D_r-\{r\})$ and $O=V(P)-U$. In $R$, all other deficient columns are just as numerous as the separator rows. The exterior $O$ has a PM and all edges from $U$ into $O$ end at separator rows. If $l$ selected edges leave $U$ and $o$ real holes lie in $O$, every other deficient column without a hole still needs a row. Hence $l\le o$, and $l+o$ is even by parity. The sole alternative to $l=o$ is $o=2,l=0$. Then $U$ is perfectly covered, and adjoining an exterior PM copies more than $h$ paid edges. Therefore
\[
                   l=o\le2.                                    \tag{6}
\]
Counting the interior endpoints of these edges as lost vertices gives exactly two losses in $U$.

The components $Q$ of $D_r-r$ are called pockets here. Each has a PM and $Q+r$ is factor-critical. Indeed a PM after deleting inside $Q$ must send $r$ into $Q$ by parity. Let $T_Q$ be the vertices of $J$ adjacent to $Q$. Form $K_J$ from $P[J]$ by completing each $T_Q$ to a clique.

**Pocket lemma.** The PMs on $J$ are unchanged. Each such clique is in one deletion class and its pairs are forbidden.

First, the neighbors of $r$ in a pocket are connected by the relation that deleting two of them leaves a PM of $Q$. Use the alternating ear growth of §2 in $Q+r$, rooted at $r$, with an initially fixed PM of $Q$. The first odd circuit through $r$ links its two neighbors, by matching the intervening vertices and retaining outside pairs. Thereafter grow using a boundary edge from an old vertex of $Q$ to a new one, possible by connectivity of $Q$. For any new ear incident with $r$ the other end is old and different from $r$. Take an old even alternating path from $r$ to that end, then the new ear back to $r$. Deleting the two neighbors along this odd circuit again works, since apart from $r$ the circuit consists of whole old and new matched pairs. An unused adjacency to an already reached vertex is treated by closing its old even alternating path to $r$. The initial neighbors of the paths were introduced in earlier ears. This gives connectivity and at least one partner per neighbor.

Remove pockets successively and complete their ports as each is removed. Initially no PM uses any pocket boundary. Any PM restricts to $J$ and the exterior rows are needed by their other odd columns. For the induction temporarily delete a pocket without completing any new pairs. Every resulting PM extends by its internal PM. The connected allowed graph on $J$ survives, since interior PMs and all pocket PMs can be freely combined with an exterior PM. If two compatible pocket neighbors attached to different jointly deletable ports in this temporary graph, the two contacts could be used in a PM before removal. This contradicts the invariant. Transitivity of deletion classes on $J$ and the connected neighbor relation put all ports in one class, including distinct ports sharing one neighbor via its partner. Completing the class adds no PM by §2, establishing the invariant. Finally restrict to $J$, using that $O$ has a PM. All new pairs are forbidden, so their endpoints are in the same class in the final $K_J$ as well.

**Projection.** In a pocket with $j$ losses the number of selected contacts has parity $j$. Leave $j$ ports unpaired and pair the rest arbitrarily by clique edges. When $j=2$ and there are no contacts, pairing everything elsewhere would give a PM on $J$ copying more than $h$ edges, impossible. Thus this operation always works. Direct losses on $J$ and the unpaired ports make the two holes of a near-PM in $K_J$. Its score is exactly the component's contribution, since artificial pairs are forbidden. With a local score cap $s$ every port set has size at most $3s+2$. At most one selected row pair per class is possible, including artificial pairs. Each pocket has either $j$ or $j+2$ selected contacts. All these facts are necessary for a positive global branch. Later we only need soundness of a realized branch, even if it uses fewer paid edges than predicted.

## 7. Simultaneous localization and the algorithm

The following explicit enumeration avoids any nesting assumption on different $U$ sets. It also explains why exterior forbidden-edge switching cannot implement arbitrary interacting clause constraints at fixed $c$.

1. Compute real allowed edges by testing $\nu(G-x-y)=n-1$. Calculate $D,B,C$ by vertex-deletion tests and take the ordinary allowed components on $C$. Guess the set of at most $h$ ordinary components with more than $h$ paid edges, called large below. Outside them enumerate disjoint paid edges exactly, at most $h^2$ in small ordinary components plus half the bounded real deficient order. Compute their score by weighted maximum matching on the real graph. Choose positive integer score caps $s_J$ for the large components with sum at most the unused budget. If there is no large component, simply fill to $n-1$ by a maximum forbidden-edge matching on unused real vertices, trimming any excess.
2. Guess the two real holes avoiding the fixed paid endpoints. For each large component enumerate the selected edges of its cut $\delta U$ by (6), all free. Require exact agreement on overlapping cuts and disjointness of distinct choices. This determines the two losses for each $U$. For each $J$ call a pocket special if it contains a loss for that $U$ or meets another large component or contains an endpoint of any guessed boundary edge. There are at most $2+(h-1)+4h$ such pockets for $J$. Enumerate their exact selected contacts from $J$, in numbers $j$ or $j+2$, with the same agreement, hole and disjointness checks. This uses a bounded number of guesses, even if many pockets have the same class. All still unused edges in an enumerated boundary are now prohibited.
3. Remove holes and endpoints of all fixed edges. Outside the large components take connected components of the remaining free graph there. A component with no remaining incident free edge to a large component needs an internal free PM. Each other component can see only one large $J$, and lies in a single nonspecial pocket of that $J$. Indeed a path starting in $J$ along still available exterior edges cannot leave $U$, and its first step outside $J$ enters a nonspecial pocket. Until returning to $J$ it stays in that pocket, which misses every other large component. This also rules out a remaining edge directly between two large components. The argument uses cuts of all the large components at once. Vertices of one large component cannot be split among multiple pockets or exterior regions of another, since its allowed edges are connected and none cross those regions in a PM.
4. Group the remaining exterior components touching $J$ by their pocket in $J$. For such a group $C'$ test the empty option by a free PM. For every pair of available ports test all distinct possible contacts to $C'$ followed by a free PM on the remainder. This treats the entire group jointly, even if it has several connected components. No selected contact to a nonspecial pocket of its owner was fixed earlier. The cut guesses were included in the special test, and a contact guessed for another large component could touch this owner only by linking the two large components, already covered by an exterior cut or a special pocket. Fixing other edges with endpoints *inside* an ordinary pocket causes no problem. Those vertices are removed, and its required number of owner contacts is still zero or two by the original projection.
5. In each special pocket enumerate which $j$ of its fixed contacts give projected holes. Force the residual pair, if present, by making it the only selectable edge at both ports. Suppress all selectable edges at projected holes. For ordinary groups add the realizable port pairs to the original selectable graph on the available vertices of $J$. A group without the empty option is obligatory. If two obligatory groups lie in one deletion class reject, since at most one selected pair there is possible. Give every option of an obligatory group unit reward, even if the same pair can be realized in some other way. Its obligatory realization takes precedence. Require total reward at least the number of obligatory groups. Class membership is tested by two-vertex deletions in $K_J$. Run §5 independently with each cap $s_J$.

Every real witness gives one branch by the preceding counts. In that branch no component is asked to realize a combination outside the enumerated options. Conversely each accepted selection uses at most one pair per class by §2 applied to $K_J$ and its near-PM. Thus an optional group cannot be used twice, each obligatory group is paid once, and every selected pair has a consistent realization. Replace forced pairs by the already fixed contacts, install the chosen group matchings, and complete untouched groups and components by their empty options. Every dummy is covered, the two stated holes are real, and every real paid edge lies in the enumerated paid set or an independently checked component. PM independence bounds the sum of the scores by $h$. Discarding dummy edges gives the required witness. In the no-large branch the same conclusion follows directly by forbidden filling.

## 8. Implementation and polynomial bound

[poly.py](poly.py) provides `drop(g,c)`, `beta(g,c)` and `decide(g,b,c)` on NetworkX simple graphs. It relabels vertices. It uses matching oracles, bounded local pairings and exact boundary vectors. No SAT solver, PM enumeration or exponential matching-weight oracle is called by the decision procedure. Test infrastructure shares an import file with the solver. The optional initial search is cut off after $5000+50N$ recursive nodes and then invokes the decomposition. An offending maximum matching forbids each selected $(h+1)$-subset of its intersection. The search records one such subset through the newly added edge. Earlier prefixes are feasible, so such a subset always exists. Each branch either exposes the next vertex or takes an incident matching edge. Pruning is by those necessary constraints, the exposure budget, or the trivial disjoint-clique test. An exhausted search therefore decides correctly. `shortcut=False` bypasses it. The recursion limit is raised for the search depth. Actual memory and stack limits still apply.

For a loose explicit accounting, use $M=N+1$, $d_*=(2h+4)2^{2h+2}$ and $P_*=h^2+(d_*+3h+2)+(2d_*+3h+2)(30h+3)$. This overcounts all bounded paid edges. Enumerating those costs $O_h(M^{2P_*})$, choosing large components and holes costs $O_h(M^{h+2})$, their cut edges $O_h(M^{4h})$. For each large component there are at most $5h+1$ special pockets with at most four contacts each. All pattern guesses use $O_h(M^{8h(5h+1)})$. Remaining class, adjacency and group tests are polynomial with constant exponent (two contacts and residual matching suffice). Chain calls are additive after guessing caps and patterns. For example
\[
 O_h\!\left(M^{\,2P_*+5h+8h(5h+1)+D_0+L+30}\right)
\]
suffices in an indexed word model with cubic weighted matching. The small-$n$ kernel contributes a function of $c$ only besides preprocessing. As usual, using ordered maps or bit costs of labels merely requires polynomial overhead. None of these bounds is offered as a speed estimate.


## 9. Brick anatomy and an infinite construction

### Saved graphs

Use the labels of [brick.log](../top_end_general/brick.log). At order $2m$ the selected pairs are $(1,2),(3,4),\ldots,(2m-7,2m-6)$ and $(2m-4,2m-3),(2m-2,2m-1)$. All vectors below are **doubled**, in increasing vertex order. Unlisted masses are zero. Each shore entry gives the set, $2z$, and the number of triple-crossing PMs. All other PMs cross once.

| Graph | $2y$ | PMs | Pfaffian | Vertex / edge cuts of size three |
|---|---|---:|---|---|
| 6_2 | $(-1,3,-1,1,1,1,1,-1,2,0,1,1)$ | 25 | no | 9 / 4 |
| 7_2 | $(-1,1,1,0,2,0,2,1,1,-1,0,2,2,0)$ | 28 | no | 12 / 6 |
| 8_2 | $(-2,2,0,0,2,-1,3,0,2,0,2,-1,3,-1,1,1)$ | 23 | yes | 17 / 7 |

| Graph | Shore | $2z$ | Triples |
|---|---|---:|---:|
| 6_2 | 5 6 7 | 1 | 6 |
| | 0 10 11 | 2 | 1 |
| | 5 6 7 8 9 | 1 | 9 |
| 7_2 | 0 1 2 | 1 | 3 |
| | 7 8 9 | 1 | 5 |
| | 0 1 2 3 4 | 2 | 2 |
| | 7 8 9 12 13 | 2 | 8 |
| 8_2 | 11 14 15 | 1 | 1 |
| | 0 1 2 3 4 | 1 | 5 |
| | 9 10 11 14 15 | 2 | 1 |
| | 0 1 2 3 4 5 6 | 2 | 1 |
| | 7 8 9 10 11 14 15 | 1 | 2 |

These are individual optimal certificates, with no uniqueness assertion. The inequalities and objective are checked exactly in integers and a score-two PM exists in each graph. Both unrestricted solvers also exclude score one. The number of PMs attaining two is respectively 10, 11 and 8. Each unit-mass triple has score zero and cannot accompany another positive-mass triple.

All three graphs are nonplanar, have a $K_{3,3}$ subdivision, and have neither a two-vertex nor a two-edge cut. Both minor searches exclude an ordinary Petersen minor in each graph. [anatomy.log](anatomy.log) gives the actual paths, all cuts, every PM in sorted order, score histograms and complete ear lists. The lists start at a single edge and add one odd ear or two vertex-disjoint odd ears per step. Intermediate graphs are matching covered with perfectly matchable complements. The single double-ear steps are respectively $(0,11)+(3,10)$, $(1,2)+(5,6)$ and $(2,3)+(1,8,13,6)$ where a parenthesis denotes a path. The rest are single ears, some of length one.

For reproducibility, upper-triangular Pfaffian term signs have parity equal to the number of interlacing edge pairs. Introduce one bit per edge sign and one for the common term sign. Their sum on each PM must equal that parity over $\mathbb F_2$. The incompatible equation indices are $0,1,8,9,11,12$ and $0,3,5,6,21,22$ in the first two logs (zero-based within each graph). In the third, reverse exactly $(3,4),(5,12),(7,8),(8,13),(9,10),(10,11),(10,15),(11,14),(14,15)$ from increasing orientation. Thus nonplanarity and ordinary $K_{3,3}$ minors do not settle Pfaffian status.

For either cubic target a minor model gives a subdivision by shrinking each branch set to a tree connecting its three used attachments and taking their median, allowing coincident attachments. Conversely a subdivision suffices. The CNF gives each branch one distinct host vertex. For each target edge it requires degree one at its two branches, degree two at assigned interior vertices and zero elsewhere. Vertices have at most one role. Parity in each component forces a path between the designated ends. Discard cycles. Both targets are vertex-transitive with the full symmetric group on the neighbors of a fixed vertex (for Petersen use the disjoint two-subsets model), validating the two ordering symmetries. Solver UNSAT is finite computational evidence, without independent proof traces.

### A strip with an arbitrary number of unit cuts

For $k\ge1$ use positions $0,1,\ldots,k+1$. At every position put a high vertex $H_i$ of potential $3/2$. At each internal position put $L_i$ of potential $-1/2$. At each end add $U,V$ of potential $1/2$ and $A,B$ of potential $-1/2$, with separate copies at the two ends. Include exactly the distinct pairs satisfying
\[
                     y_x+y_y\ge |i(x)-i(y)|.
\]
Select $L_iH_i$ in the interior and $UV,AH$ at each end, leaving the two $B$ vertices. There are $2k+10$ vertices. Use mass one at every consecutive gap, all odd cuts because each end has five vertices and internal positions have two. Every selected edge has potential sum one at distance zero. Other inequalities hold by construction. The potential total is $k+3$, the mass total $k+1$, proving score at most two. For equality use $UV,AH_0,BH_1$ at the left, $L_iH_{i+1}$ throughout, and $AU,BV$ at the right.

**Bicriticality.** The negative vertices are independent. Each has a clique as its positive neighborhood, the three consecutive highs for an interior low, and $U,V$ plus the two nearest highs for an end low. Every nonempty set of negative vertices has at least its size plus two positive neighbors. For an interior subset take all the corresponding highs plus the two just beyond its extreme indices. Each end represented adds its own two $U,V$ vertices and costs at most two lows. If there are no internal members, use also the two nearest highs at one represented end. Hall therefore works after any two positive deletions. To delete one or two negatives, first substitute for each a distinct fictitious deleted positive neighbor, avoiding any actually deleted positive. This is possible since each has at least three choices. Match all negatives to the other positives as before. For each actually deleted negative, pair its fictitious neighbor with its assigned mate by the clique property. This proves bicriticality.

**Connectivity.** The highs induce the third power of a path, connected after at most two deletions. The two $U,V$ at either end see the nearest three highs. Every surviving negative sees at least one surviving positive. Hence the graph is 3-connected and is a brick. The same connectivity holds at $k=1$. The edge count is $6k+30$. The construction gives arbitrarily long chains where every unit cut must have some triple and the sets of PMs tripling different cuts are disjoint. Nonplanarity follows already from the two end lows and the two $U,V$ joined to both nearest highs and the edges among positives. More directly the end contains a $K_{3,3}$ subgraph with sides $\{A,B,U\}$ and $\{V,H_0,H_1\}$ at the left. The strip is sparse with bounded degrees, without a degree-four claim. [families.log](families.log) verifies the construction through order 50. For optimal near-PM score exactly two at all orders one can also argue below.

**Why score one cannot persist in these bricks.** For a bicritical graph summing the inequalities over a near-PM gives
\[
 m-1+\sum_{e\in W}\sigma_e\le h-y_u-y_v+\sum_{S:t_S=0}z_S,\quad
 t_S=|W\cap\delta S|.
\]
There are at most $m-2$ closed cuts by nesting and possible sizes. In a brick each has mass at most $h/2$. At one this gives $m\le6$. For $k=1$ the unrestricted two-solver result in [large.log](large.log) excludes score one. The unbounded family assertion already holds on the tail $k\ge2$ by the displayed bound.

## 10. A planar obstruction at three

Here is a self-contained, deliberately loose ceiling. In a brick with score at most two put $z_i=0$ for any absent closed cut size, otherwise use its mass. Index by the $m-2$ possible sizes $3,5,\ldots,2m-3$ from the first hole. By the last display and $y_u,y_v\ge-1$,
\[
                \sum_i(1-z_i)+\sum_{e\in W}\sigma_e\le3.        \tag{7}
\]
Call an index bad if $z_i<0.99$ or if it ends a consecutive pair of present cuts whose two intervening vertices have selected-edge slack above $0.01$. There are at most 300 bad indices, since intervening pairs are distinct. Fourteen consecutive good indices give thirteen two-vertex layers with selected pairs. No additional positive cut separates the members of such a layer. A separating cut compatible with both adjacent closed cuts would either separate the holes at an intermediate odd size, impossible between consecutive odd sizes, or cut off an odd subset of the two intervening labels, necessarily trivial. More explicitly, the two labels lie in the central region between the adjacent cuts. A compatible cut splitting them must keep each whole outer region on one side. If the two outer regions are on opposite sides, adding one vertex to the left odd size gives an even size. If together, the opposite shore is a singleton.

Write $a_i$ for the smaller potential, $b_i$ for the larger, and call the two labels low and high within that layer, with arbitrary tie breaking. Thus
\[
 -0.5\le a_i\le0.505,\qquad 1\le a_i+b_i\le1.01,\qquad b_i\le1.51.
\]
Here “low” on a vertex denotes this ordering only. The distance between layers is at least $0.99$ times the index difference. Outside labels have $y\le2$. Number the layers $1,\ldots,13$.

Delete layer 7. By 3-connectivity some edge bypasses it between the left and right. No outside endpoint is possible, since there are too many intervening cuts. No edge between regular layers spans four steps. Thus the endpoints lie in layers 5 through 9 and their sum is at least 1.98. At least one has potential at least 0.99 and its partner has potential at most 0.02.

Now propagate from that layer to cover layers 5 through 9. If $a_i\le0.12$ in this range, its low has no neighbor two layers away or farther ($0.12+1.51<1.98$), none outside the run, and no adjacent low. Minimum degree three forces the two neighboring highs in addition to its mate. Hence $a_{i\pm1}\le a_i+0.02$. At most four propagation steps give $a_i\le0.10$ throughout layers 5 through 9, with all the adjacent-high incidences just proved.

For $i=6,7$ delete the highs of layers $i,i+1$. To connect across that gap the two remaining lows cannot cross. A bypass must go from at most $i-1$ to at least $i+2$, and thus exactly between those two highs, since four steps are impossible. This forces $H_5H_8$ and $H_6H_9$. Take the three lows $L_6,L_7,L_8$ with their three high neighbors each, and those two extra links. Suppress $H_5,H_9$. The result is $K_{3,3}$ on the three lows and $H_6,H_7,H_8$. This contradicts planarity.

Thus $m-2\le300+301\cdot13$ and **order at most 8430** suffices. A standard optional sharpening uses the Cunningham–Marsh integral laminar matching dual. Add a large even constant to all edge weights to force perfect cardinality, convert each odd-set internal multiplier to half that mass on the cut and add the same half to potentials inside, subtract half the constant at each vertex and absorb singleton cuts. Then $y,z,\sigma$ are half-integral. Every bad index costs at least one half in (7), so at most six are bad and **order at most 198** follows. The polynomial algorithm and the first ceiling are independent of this additional theorem.

[planar.log](planar.log) gives planar brick witnesses of orders 10, 12, 14 with maximum degree four. The searches at 16, 18, 20, 22 reached their model limits. There is a large gap between the witnesses and either ceiling. Planar matching-covered graphs that have tight cuts remain unbounded, for example the earlier flexible family, also tested here. No assertion on the largest planar positive brick follows from the search limits.


## 11. Hardness attacks and the distinction for input $c$

### Why the proposed fixed-slack mechanisms fail

* In one matching-covered graph, every positive instance has bounded allowed cutwidth by §4. The individual triple conflicts are implicit. Across a cut their entire effect is captured by the conditional optimum vector in §5, regardless of the number of PMs or the intended clause family.
* Odd pieces with no internal PM do not provide unrestricted memory in $D$. The universal unpaid apex gives (3) and the actual row balance excludes five holes. Gluing them in an elementary graph is already covered by the dual argument.
* Independent components really can cooperate. Join two copies of the earlier flexible family by one bridge between designated free ends. Join three in a path for $h=3$, using distinct original holes in each interior copy. Take the earlier score-one witnesses and the bridges. The two end holes remain and the bridges cannot occur in a PM by even shore parity. Score is additive. A second construction uses the five-row core with levels $0,0,1,1,1$ versus $0,0,0,1,1$, and the same threshold adjacency. Connect both level-zero rows to every vertex of a flexible graph. Core columns require all rows in a PM. Select the three high-to-low core edges and route the two low rows to the two flexible holes. This has score two, with a large active component in a pocket. [adversarial.log](adversarial.log) exercises both patterns. The two-unit score budget permits these examples and still bounds all nonlocal interactions by §§6–7.

For clarity the flexible graph used in these tests has the path $a_1,b_1,\ldots,a_t,b_t$, chords $a_i a_{i+2}$ for $1\le i\le t-2$, $b_i a_{i+2}$ for $2\le i\le t-2$ and edges $xy,xb_t,yb_{t-1},ya_{t-1}$. Select $b_i a_{i+1}$ for $i<t$ and $xy$. If a PM uses $xy$, the diagonals are forced backwards. Otherwise $xb_t$ is forced. If $ya_{t-1}$ is used the last available consecutive shift and earlier diagonals are forced. With $yb_{t-1}$ the row count forces one $a_i a_{i+2}$, earlier diagonals, then $b_i a_{i+1}$ and all subsequent two-step shifts. This describes all PMs and covers all edges with one selected edge per PM. Drawing the chord intervals on alternate pages by parity of $i$, nesting the shorter same-index chords, and adding $a_{t-1},y,x,b_t$ and $yb_{t-1}$ opposite the final long chord proves planarity.

The disjoint $K_2$ padding preserves a given threshold $r=n-c_0\ge1$ when $n,c_0$ both increase by the number of copies. A non-full copy supplies a one-step augmentation. The full value increases by one per copy, so shift $b$ too. This preserves planarity and existence of a PM, but destroys connectedness and the brick and connected matching-covered promises. Connecting the padding by one edge can change the answer even on trees. Use $n=2c_0+1$ diagonal pairs, with links from row $i$ to column $i+1$ for $0\le i<c_0$ and from row zero to all remaining columns beyond $c_0$. The PM is unique by triangularity. A near-PM differs along one alternating path, with no cycles by uniqueness. Its cost is the number of pairs on the corresponding directed path, and every directed path is realized by shifting its pairs. Thus $R=c_0+1=r$. The disjoint pair preserves it. Joining the last row of the long path to the new column increases it by one. See [extensions.log](extensions.log). There is no fixed-$c$ NP-hard starting point from the mechanisms considered unless P equals NP.

### Variable $c$ is NP-complete even on bricks

The following adapts the radius-three [bipartite reduction](../matching_note.md) by just two extra edges. Here $c=n-3$ grows. Start with an $a\times a$ binary matrix and $1\le p\le a$ asking for a $p\times p$ all-one submatrix (Balanced Biclique, balancing the sides by isolated vertices). Pad with two all-one rows and two all-one columns. Set $t=a+2$, $q=p+2$, $m=2t+4$, $n=m+1$. The padded test at size $q$ is equivalent, since at least $p$ original indices of each type survive.

Use $m$ ordinary rows and $m$ ordinary columns, first $t$ low on each side, the rest high. Keep all ordinary cross edges except low-by-low ones indexed by ones in the padded matrix. Add a row $x$ adjacent to a fixed set $Q$ of $q$ high columns and a column $y$ adjacent to a fixed set $P$ of $q$ high rows. This is the bipartite instance. For the brick add one edge inside $P$ and one inside $Q$.

In the bipartite instance every nonempty row set $S$ has at least $\min(n,|S|+2)$ neighbors. For $x$ alone use $q\ge3$. With a low ordinary row and no high one, use $m-t=t+4$ high columns against at most $t+1$ rows. With a high row only $y$ can be missed and then $S$ avoids $P$. Thus deleting up to two rows and an equal number of columns leaves a PM by Hall. All cross edges are allowed. After two deletions on the same side in the enlarged graph take the added edge on the opposite side and apply the two-row two-column statement. This proves bicriticality. Deleting any two vertices leaves surviving ordinary high vertices on both sides joined to each other and to all ordinary opposite vertices, with $x,y$ attached when present. The graph is 3-connected.

For a YES rectangle match its $q$ rows to $Q$ and $P$ to its $q$ columns. Match remaining lows to highs across the graph and complete high-to-high. This is possible since $m-t-q\ge t-q$. Leave $x,y$ free. A path of cost at most three would have to go through a matched edge between $Q,P$ or an edge of the missing rectangle. The added edges cannot help, since after the first and before the last matching steps the vertices are the chosen low rows and low columns.

Conversely consider **any** near-PM. If both new edges are selected, the free ends are opposite. The free row sees both ends of the selected $Q$ edge, the free column sees both ends of the selected $P$ edge, and all middle links exist. This gives cost three. If just the $P$ edge is used there are two free columns. Both see its endpoints, giving cost two. The $Q$ case is symmetric. Thus a successful witness uses only cross edges.

Write its free ends as a row and a column. From any free ordinary row an ordinary target column is reachable in at most two steps. Among at least $m-t$ ordinary neighbors either the target is free there or one has a mate adjacent to the target, since only $t$ ordinary mates and possibly $x$ can miss it. A free $y$ is then reachable within three via the matched ordinary column of a row in $P$ (or directly if that row is free). Reaching an ordinary matched column by this argument means ending the forward step there before reversing its match. From free $x$ an ordinary free target is reachable within three by first taking a neighbor in $Q$ and its ordinary mate, unless already successful. All these cross-edge walks may be shortened to simple augmentations by directing nonmatching edges forward and matching edges back, deleting cycles.

Only free $x,y$ remain. The mates of $Q$ cannot meet $P$, and the columns matched to $P$ cannot meet $Q$, or cost two suffices. Every edge between the $q$ mates of $Q$ and the $q$ mates of $P$ now yields a simple cost-three augmentation. Thus the entire rectangle must be missing. This proves the equivalence without prescribing the matching, holes, or colors of the holes. Setting $b=n-1$ proves full hardness as well. For planar arbitrary-deficiency graphs with input $c$, full hardness already follows at $r=1$ from planar minimum maximal matching, restricting to $n\ge2$ by handling the smaller cases directly.

## 12. Verification record

All new artifacts are in this directory. The checks use Python 3.12.14, NetworkX 3.7 and python-sat 1.9.dev27 with CaDiCaL 1.9.5 and Glucose 4. [common.py](common.py) locates the earlier read-only dependencies and helpers. Run in this directory with Python 3.12 and bytecode disabled. Each driver writes its own log.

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

* [atlas.log](atlas.log) covers all 1,253 atlas graphs with 57,978 matchings and 3,528 valid graph/parameter checks using independent simple paths. The raw drop test disables the shortcut. The atlas has $n\le3$, so its $c=3$ slice is radius zero. Another 142 full-value checks on 24 seeded graphs include larger $n$ and nontrivial small-kernel cases.
* [baseline.log](baseline.log) contains 190 two-engine checks with 141 YES. All inherited 18 flexible, 25 in-domain targeted, 90 seeded and 45 archived probe cases are included at three. Four positive brick records are checked at two, three and four. [large.log](large.log) has 43 additional checks with 25 YES on the strip, lifts, sharp witnesses, covered and deficient cases, wheels and ladder-clique graphs through order 56. An $r$-rung ladder has Fibonacci-many PMs by conditioning on the first rung. A single link to an even clique is forbidden. This exercises exponential PM families without listing them.
* [adversarial.log](adversarial.log) has 73 unrestricted comparisons with 53 YES. The separate direct tests call the simultaneous planner with two and three components, obligatory contacts and special holes. Seeded and odd mixtures exercise the decomposition with the shortcut off. The instrumented chain tests use smaller step bounds to force nontrivial vectors, including negative trials at score one. [extensions.log](extensions.log) adds seven comparisons with three YES, both-engine exact local $p$-hole tests for 1, 3 and 5, and successive transitions on strips with 4, 8, 14 interior layers. At 14 layers there were 15 stored states and 21 multi-edge crossing indices processed. The smaller artificial limits in these tests have no role in the proof. Full runs use the theorem's loose bounds.
* The four comparison logs above have **313** unrestricted comparisons in total (case counts, allowing repeated graphs and different parameters), **222 YES** and **91 NO**. [compare.py](compare.py) has one variable per edge and hole, one exact choice at each vertex, and the exact number of holes. Each offending maximum matching from an integer weighted matching call adds its at-most-$h$ constraint. Each iteration eliminates its model. UNSAT excludes every witness and success is checked by a global optimum. For disjoint cliques every partial matching extends and a single total bound suffices. The two SAT engines share the matching separation oracle. Independent small-path, explicit-PM and certificate checks cover different failure modes. No enumeration of all PMs occurs in the solver.
* [planar.log](planar.log) uses prescribed normal form only for **graph generation**. Positive graphs receive separate unrestricted tests. [anatomy.log](anatomy.log) is a finite exhaustive diagnostic, including PM lists. [families.log](families.log) uses vertex connectivity and all pair deletions. [variable.log](variable.log) contains 90 unrestricted computations (46 YES and 44 NO) on the bipartite and brick reductions, including zero, one, diagonal and seeded matrices and smallest, intermediate and full target sizes. [variable.py](variable.py) uses the equivalent exact cost-three test. A reach bit means an exposed vertex sees the partner of the bit's vertex. Each exposed vertex has exactly its degree in such reachable vertices when no adjacent holes exist. An edge from a reachable vertex to the other hole gives cost two. An edge between the two reached sets gives cost three when the two matched edges differ, or cost two if they coincide. Conversely every short augmentation violates one of these tests. All holes and edges are variable. Every positive model also passes the global weighted score test.
* [breakers.log](breakers.log) separates direct graph synthesis from projected impossibility checks. For degree seven choose seven exits in the graph after deleting the exposed vertex. Fix the near-PM there up to relabeling. The second hole cannot be an exit at these sizes, since it would copy the whole near-PM. Classify the seven exits by whole matched pairs and singles. Require a PM after every designated exit deletion and separate all overlap violations. Both engines exhaust every pattern at 9, 11 and 13 remaining vertices. For factor-critical bound violations at orders 7, 17 and 27 the direct searches exhaust at 7 and both reach the **40-model limit** at 17 and 27. The analytic proof of (3) is essential. Neither limit is an exclusion.
* Independent graph-level assignment searches require a graph containing the marked partial diagonal, a PM certificate for every row-column deletion and a Hall obstruction after deleting each triple of marked pairs. For propagation they also forbid all completing permutations on the residual squares (order at most six). Simultaneously permuting the marked indices allows sorting their incidences to the missing rows and columns. These tests impose no potential constraints. Both engines return SAT at one missing pair and order five per side and at two missing pairs and order eight per side, and UNSAT at six and nine respectively. The positive graph models are also checked with both unrestricted overlap solvers, adding the edge between the two unmatched rows in the two-missing case. These auxiliary searches are separate from the 313 comparison cases.
* Projected assignment tests relax to just the integral potentials and a marked partial diagonal. At one and two missing pairs the boundaries 5 and 8 are feasible and 6 and 9 are UNSAT. A separate 13-layer half-integral window CNF has a model without the obstruction ban and is UNSAT when the specified subdivisions are forbidden. It enforces local minimum degrees and the two bypass requirements, and leaves the ends unconstrained. The remaining projected cardinality and arithmetic checks cover the exposure slots, cone charges, deficit count, low-point span, class-side count, one-pair restriction and conservative region/interface arithmetic. They check consequences of stated bounds. In particular the density count relaxes the individual contributions in (5) independently and tests whether their sum can exceed 726 labels at two. They cannot establish the dual, path, or localization lemmas. [check_logs.py](check_logs.py) checks saved outcomes with assertions enabled. There are no independently certified SAT proof files.

## 13. Lean readiness

No Lean files or builds were started. A useful dependency order is the following.

1. Reuse the matching, exposure, row parity, dummy completion, deletion-class and pocket lemmas after checking their hypotheses against the earlier development. Generalize the assignment slack and missing-pair counts, and separate real versus free contacts.
2. Formalize the cone apex cancellation with arbitrary odd $p$. This short argument is independent of the chain. Formalize the arm construction and the two-level equality examples separately.
3. Represent the laminar support by a rooted finite tree with nonnegative lengths and vertex labels. Prove the adjusted-potential inequality, centroid and small-side lemma. A boundary at a node can be encoded by subdividing an incident edge with a zero-length final segment. For (5) use a finite edge sum after subdivision, classifying clipped paths by the two directions of their endpoints.
4. Lift the bounded-difference chain through contractions with parallel edge identity. Prove the exact-crossing splice and the reward dominance invariant before implementing state enumeration. Then prove simultaneous localization using the removal of all fixed boundary endpoints before assigning residual components.
5. Prove the strip by Hall and the clique-neighbor substitution. For the planar obstruction use the rational $99/100$ version to avoid any integral-dual dependency. Keep the finite SAT statements outside the mathematical dependency graph. Separately formalize the two-added-edge case analysis in the input-$c$ reduction.

The highest-risk proof obligations are the clipped-path sum for edges entering and leaving the same portion, the simultaneous boundary bookkeeping, and splicing conditional on a whole crossing set. None of the fixed-$c$ complexity claims relies on synthesis exhaustion or the exact order of a largest planar brick.
