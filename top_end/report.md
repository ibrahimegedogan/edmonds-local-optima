# The top of the matching and independence hierarchies

## Foreword

How small can a matching be if every augmenting path needs almost as many new edges as a maximum matching contains? One edge below maximum, a long shortest augmentation means small overlap with every maximum matching. This gives a polynomial test on general graphs at distance one and a fixed-parameter algorithm on bipartite graphs at any distance from the top.

We ask the same question for independent sets. The input is a finite simple undirected graph and a size budget $b$. The *co-budget* $c$ measures how far the allowed improvement radius lies below the global optimum. For either problem, can a local optimum have size at most $b$? We study fixed $c$, parameterization by $c$ and unrestricted input $c$ separately.

**Example.** On the path $1,2,3,4$, the middle edge alone is a matching $M$. The only augmentation replaces it by both end edges. This path has three edges but costs two new edges. The unique maximum matching avoids $M$. At maximum size $n=2$ and co-budget $c=1$ the radius is one, so $M$ witnesses a strict drop below $n$.

Add the edge joining vertices 1 and 4. They are free in $M$, so its shortest augmentation now costs one. A maximum matching now contains $M$, although the old maximum matching still avoids it. We must maximize overlap over **all** maximum matchings.

## 1. Classification and conventions

Write $N=\lvert V\rvert$ and $m=\lvert E\rvert$. The matching number is $n=\nu(G)$, the deficiency is $\delta=N-2n$, and the independence number is $\alpha=\alpha(G)$. A PM is a perfect matching. For matchings take $1\le c\le n-1$ and radius $r=n-c$. For independent sets take $1\le c\le\alpha-1$ and radius $r=\alpha-c$.

A feasible set is locally optimal at radius $r$ if no larger feasible set uses at most $r$ new elements. A *strict drop* asks whether some local optimum is smaller than the global optimum. The *full decision* asks whether the minimum local size is at most the supplied nonnegative integer $b$. At $c=0$ compare $b$ directly with the global optimum. Some structural results also cover radius zero, where every feasible set is locally optimal.

**Theorem (classification at the top).** Let $G$ be a finite simple undirected graph. Given a nonnegative integer $b$, ask whether there is a matching or, respectively, an independent set of size at most $b$ that admits no larger feasible set with at most $r$ new elements.

* For matchings with $n=\nu(G)\ge2$ and $r=n-c$, $1\le c\le n-1$, the decision is polynomial on general graphs at $c=1$ and fixed-parameter tractable in $c$ on bipartite graphs.
* For independent sets in bipartite graphs with $\alpha=\alpha(G)\ge2$ and $r=\alpha-c$, $1\le c\le\alpha-1$, the decision is co-W[1]-complete in $c$ and polynomial for every fixed $c$.

### Proof overview

**General matching at one.** The [overlap identity](#2-common-matching-facts) converts a strict drop into a matching one edge below maximum. At $c=1$ the witness can use only edges that occur in no maximum matching. A single [matching test on those edges](#41-exact-answer-at-one) finishes the decision once we have identified them.

**Bipartite matching for parameter $c$.** Guessing the edges outside a long shortest path gives an XP algorithm, whose exponent depends on $c$. The [level count](#32-a-bound-on-the-flexible-part-with-unbounded-deficiency) shows that a witness forces all but at most $3(c-1)+2$ edges of any maximum matching to belong to every maximum matching. Enumerating only the remaining choices removes $c$ from the polynomial exponent, even with unbounded deficiency.

**The obstruction at two.** The [planar nonbipartite family](#43-the-flexible-part-is-unbounded-already-at-two) has arbitrarily many allowed edges in its witness, but each PM uses just one. It shows why counting individually allowed edges cannot extend the bipartite argument to general graphs.

**Bipartite independent sets.** The [Hall tests](#51-hall-tests-and-a-short-candidate-list) give a short list of candidates. A clique in the source graph supplies a short improvement that rules out the only eligible candidate in the [hardness construction](#52-hardness-has-the-complementary-sign). This explains the complement in co-W[1]. For membership we encode simultaneous violations for all candidates by [one Clique instance](#53-membership-in-co-w1).

### Complexity by input regime

The later general-graph algorithms settle [$c=2$](../top_end_general/report.md) and [every fixed $c\ge1$](../top_end_c3/report.md) in polynomial time. Their general fixed-$c$ classification is XP. Fixed-parameter tractability in $c$ on general graphs remains open here.

| Object and class | $c=1$ | Each fixed $c\ge2$ |
| --- | --- | --- |
| Matching, balanced bipartite with a PM | Linear | P |
| Matching, arbitrary bipartite | Linear for a drop, linear for the full decision given $n$ | P |
| Matching, general with or without a PM | P | P |
| Matching, planar general | P | P |
| Independent set, bipartite | P | P |

| Object and class | Parameter $c$ | Unrestricted input $c$ |
| --- | --- | --- |
| Matching, balanced bipartite with a PM | FPT | NP-complete¹ |
| Matching, arbitrary bipartite | FPT | NP-complete |
| Matching, general with or without a PM | XP | NP-complete¹ |
| Matching, planar general | XP | NP-complete without the PM promise². The PM case is open here. |
| Independent set, bipartite | co-W[1]-complete, XP | NP-hard and coNP-hard, in $\Sigma_2^P$. The exact level is open here. |

¹ For the PM case use the [existing fixed-radius theorem](../matching_note.md) at radius 3 and $b=n-1$ on its unbounded hard instances, mapping $c=n-3$. General graphs include the bipartite instances. If a genuinely non-bipartite instance is required, add a disjoint $K_4$, add two to $b$ and recompute $c$ at the same radius. Every maximal matching of $K_4$ is perfect and the minima add over components.

² At $c=n-1$ the problem is minimum maximal matching. [Yannakakis and Gavril](https://doi.org/10.1137/0138030) give hardness on bipartite and on planar graphs. The same padding works for a required odd cycle. These input transformations do not bound $c$. Finitely small exceptional matching numbers can be handled directly.

In the unpromised bipartite row, computing $n$ first is polynomial. The distinction about linear time matters when the input contains $b$ but omits $n$.

The [Lean 4 proofs](lean/README.md) cover finite matching criteria, the PM enumeration in §4.3 and the independent-set reduction. Section 6 explains the scope of the 200 formal theorems. Running times and complexity classifications are outside Lean. The [literature and source checks](literature.md) make no priority claim. The [reproduction record](#7-reproduction-and-scope-of-the-checks) describes the finite tests.

### The replacement rule

We use [Manlove, Definition 2.4.2, printed p. 26](https://theses.gla.ac.uk/536/) and [§5.3.6, printed p. 92](https://theses.gla.ac.uk/536/). In a single step remove $j-1$ elements and insert $j$ previously absent ones, for some $1\le j\le r$, retaining feasibility. The order takes transitive closure, whose maximal elements are exactly those with no first step.

For these hereditary systems a larger feasible set with at most $r$ new elements suffices. Trim new elements until the gain is one. The radius is $r=n-c$ or $r=\alpha-c$. The thesis uses $k$ in two roles. Its fixed-radius conjecture and the varying co-budget question are distinct.

## 2. Common matching facts

An augmentation is a simple path between distinct free vertices, alternating outside and inside $M$ and starting and ending outside. Its cost is its number of new edges. A path of cost $j$ has $2j-1$ edges. Write $\ell(M)$ for the minimum cost, with value $+\infty$ at a maximum matching. The symmetric difference with a larger matching contains an augmenting component. Conversely a flip is a replacement. Thus $r$-maximality means $\ell(M)>r$. Write $\beta_r$ for the minimum size of such a matching.

### Charging and lifting

Before testing a single size, we must know when a strict drop determines the entire minimum.

**Lemma (size of a witness).** Let $G$ be a finite simple graph with maximum matching size $n\ge1$ and let $1\le c\le n$. If some matching below size $n$ admits no augmentation with at most $n-c$ new edges, one of size $n-1$ has this property. For $n\ge2c-1$, every smaller-than-maximum matching with the property has size $n-1$.

**Proof.** First bound how far a matching can lie below maximum. Then increase its size while preserving the cost restriction.

**Charge disjoint augmentations.** Comparing $M$ with a maximum matching gives at least $a=n-\lvert M\rvert$ vertex-disjoint augmentations in their symmetric difference. They use distinct new edges of that maximum matching, so

$$
a\,\ell(M)\le n\quad(a>0).
$$

For a local optimum $a(n-c+1)\le n$. If $n\ge2c-1$, then $2(n-c+1)>n$, forcing $a\le1$.

**Lift to size $n-1$.** If a shortest flip from $M$ to $M'$ already reaches maximum, its new cost is infinite. Otherwise flip a second shortest path to obtain $M''$. The first and last matchings differ by at least two components augmenting $M$. Together these use at most as many new edges as the two flips, so

$$
2\ell(M)\le\lvert M''\setminus M\rvert\le\ell(M)+\ell(M').
$$

Subtracting $\ell(M)$ gives $\ell(M')\ge\ell(M)$. Repeat up to size $n-1$ to prove the lemma.

**Read off the minimum.** For $n>0$ let $R$ be the maximum cost at size $n-1$. A strict drop is equivalent to $R>n-c$. When $n\ge2c-1$ we obtain $\beta_{n-c}=n-\mathbf{1}[R>n-c]$. For smaller $n$, a strict drop alone need not decide every budget.

**Sharpness.** The bound is sharp at $n=2c-2$ for $c\ge3$. Take two disjoint paths on $2(c-1)$ vertices each, and leave just the ends of each path free by matching the interior consecutively. Each component costs $c-1$ to augment. Together the paths leave a deficit of two at radius $c-2$.

### Measuring overlap

To test a proposed matching in a general graph we need a criterion that applies even when an alternating walk repeats vertices.

**Lemma (overlap).** For a matching $M$ of size $s<\nu(G)$ in a finite simple graph $G$, the minimum number of new edges on a simple augmenting path satisfies

$$
\ell(M)=s+1-\max_{\lvert F\rvert=s+1}\lvert F\cap M\rvert,
$$

where $F$ ranges over matchings of $G$.

**Proof.** Flipping a shortest augmentation gives a matching of size $s+1$ retaining exactly $s+1-\ell(M)$ edges of $M$. The maximum overlap is therefore at least this large.

Conversely, take $F$ attaining the maximum. An augmenting component of the symmetric difference has cost at most $\lvert F\setminus M\rvert=s+1-\lvert F\cap M\rvert$. Rearranging gives the opposite inequality and proves equality.

**Enforce the cardinality.** Add $N-2(s+1)$ mutually nonadjacent dummy vertices complete to the original vertices and solve a weighted PM problem. Each resulting PM uses exactly $s+1$ original edges and every such matching extends. This gives polynomial verification in general graphs without any assumption about alternating walks. It also minimizes a cost at any prescribed size with that size substituted for $s+1$.

At $s=n-1$ the strict-drop witness test becomes

$$
\begin{aligned}
\mu(M)&=\max_{F\text{ maximum}}\lvert M\cap F\rvert\le h,\\
h&=c-1.
\end{aligned}
\tag{1}
$$

In the four-vertex example, adding the last edge raises $\mu(M)$ from zero to one. The overlap identity gives the drop in cost from two to one.

Call an edge **allowed** if some maximum matching contains it and **forced** if all do. Test allowance by deleting its two ends and checking matching number $n-1$, and forcedness by deleting just the edge.

A vertex exposed in any one maximum matching has only allowed incident edges. Its neighbor is matched, and we may swap the neighbor's partner.

### Small matching number in any graph

When $n<2c-1$, take the endpoints of a maximum matching as a cover of size $2n$. Outside it retain at most $n+2$ vertices per equal neighborhood in the cover. The outside is independent. Any matching uses at most $n$ outside vertices, so by permuting twins we may place it in the retained graph.

An augmenting path in the original uses only matched vertices and two free ends. Missing free endpoints can be replaced simultaneously by unused retained twins, even from the same class. The converse follows by inclusion. This preserves every candidate size and cost, including maximum size.

Enumerate matchings on at most $2n+(n+2)2^{2n}$ vertices. This is FPT in $c$ and handles isolates and empty shores.

## 3. Bipartite matching

We first guess the few matched edges outside a long shortest path and reconstruct the rest in linear time per guess. This gives XP. We then use the path to prove a bound on the edges that can vary among maximum matchings. That bound gives FPT.

### 3.1 A linear reconstruction after guessing the exterior

**Read the order from a shortest path.** Use shores $L,R_0$. From a size-$n-1$ witness take a shortest path

$$
u_1-v_1=u_2-v_2=\cdots=u_t-v_t,
$$

where $u_i\in L$, $v_i\in R_0$ and equals signs mark matched edges. Exactly $q=n-t\le c-1$ matching edges $E_0$ lie off the path. In the graph induced by the path there is no $u_iv_j$ with $i<j$. Such an edge would bypass $j-i$ new edges along a simple augmentation.

Row $u_1$ has degree one, and every later row has both its diagonal and predecessor. Peeling the sole degree-one row together with its neighbor leaves the same property on the suffix. A single pair peels normally. An empty suffix terminates.

**Remove the exterior.** In a graph with a PM this is precisely the graph remaining after deleting the ends of $E_0$.

With arbitrary deficiency, all additional vertices in the remainder are free. For $t\ge2$ no two free vertices are adjacent. An extra free left vertex can see only $v_1$, since starting at $v_j$ for $j>1$ gives a cheaper suffix. An extra free right vertex can see only $u_t$ by the prefix argument.

Consequently delete isolates and retain one representative per **initial** group of leaves sharing a neighbor, on both shores. This only changes the identity of a free end. No row or column internal to the path was a leaf.

For $t=1$ the residual matching number is one, since $E_0$ is disjoint from it and has size $n-1$. A bipartite graph with matching number one is a star plus isolates, and the same rule leaves one edge. Do not merge newly created leaves during the peel.

**Reconstruct the matching.** Try all disjoint sets $E_0$ of at most $c-1$ edges. Apply the preceding deletions, reject an empty or unbalanced remainder, peel, and check **each predecessor edge** $u_{i+1}v_i$. Reconstruct

$$
M=E_0\cup\{u_{i+1}v_i\mid1\le i<t\}.
$$

**Check the original graph.** Require size $n-1$. Run alternating breadth-first search from **all** free rows in the **original** graph, charging one per forward step and zero for a matched return. Accept exactly when $\ell_G(M)>n-c$.

This last check guarantees soundness. The shortest-path argument guarantees completeness. No connectedness assumption is used.

**When $c=1$.** Even without knowing $n$, trimming initial leaves and isolates preserves matching number, since one edge at most uses each group. A successful peel certifies a PM of the trimmed graph, so its length supplies $n$. The final test works with this value. Failure gives no strict drop. On failure a size comparison with $b$ may still need a maximum matching computation.

**Cost per guess.** With adjacency lists, degrees, a live-neighbor scan at each removed row, and a set or queue of degree-one rows, each trial takes $O(N+m)$. Each edge is scanned constantly often.

There are at most $\sum_{j=0}^{c-1}\binom mj=O(m^{c-1})$ trials for $m\ge1$, using $\sum 1/j!\le e$. Disjointness and subset generation fit this bound with the per-trial linear work.

On the balanced PM promise this gives $O(n+m)$ at $c=1$ and $O(m^{c-1}(n+m))$ in general. This latter bound even covers computing the full minimum for small $n$ under that promise.

Branch over each row's choice of a neighbor or no mate, pruning repeated columns. The number of leaves before pruning is at most

$$
\begin{aligned}
\prod_{u\in L}(1+\deg u)&\le(1+m/n)^n\\
&\le(1+1/n)^n m^{n/2}\\
&\le e\,m^{c-1}.
\end{aligned}
$$

For the middle inequality, $(1+x)/\sqrt{x}$ increases on $[1,n]$, with $x=m/n$. Enumerate complete choices and verify each in linear time.

On arbitrary bipartite graphs the trial bound uses $N$ and excludes initially computing $n$ if needed. Section 3.2 removes the parameter from the polynomial exponent.

**Why the global test matters.** On $C_8$ delete one edge's endpoints, leaving a six-vertex path. Its interior matching costs three to augment there. Restoring the deleted edge as matched gives an augmentation of cost two around the other side, and $C_8$ is a NO instance at $c=2$. This is order-minimal under the PM promise for a shortcut through one outside matched edge, which needs at least two new edges and a residual cost of at least three.

Two disjoint edges show why unique PM alone does not give a spanning chain. The path on four vertices shows why minimizing cost at maximum size and then trimming can fail. Its middle edge belongs to no maximum matching.

### 3.2 A bound on the flexible part, with unbounded deficiency

The exterior guesses cost a factor $m^{c-1}$. To replace them by a search of size depending only on $c$, we bound how much of a maximum matching can change.

**Lemma (forced pairs).** Let $G$ be a finite bipartite graph with matching number $n\ge1$, with no restriction on deficiency. Let $M$ be a matching of size $n-1$ and let $t$ be the minimum number of new edges on an $M$-augmenting path. Then at least $n-3(n-t)-2$ edges belong to every maximum matching of $G$.

**Proof.** We assign levels to the two shores, count the crossings of each level cut, then show that most levels must be matched internally in every maximum matching.

**Define the levels.** Direct nonmatching edges from rows to columns and matched edges from columns to rows. Let $d$ be minimum number of forward steps from any free row, infinity if unreachable. Give a row level $\min(t-1,d)$ and a column level $\min(t-1,d-1)$, with infinity clipped to $t-1$.

Each graph edge has row level at least column level. Indeed this follows from the forward distance inequality on nonmatching edges.

On matched edges both endpoints have the same raw distance, since the matched return is the only way into its row. Thus a matched edge either goes up one level from column to row or is flat at the last level.

**Count the crossings of $M$.** Free rows have level zero and free columns level $t-1$. All prefixes of the shortest path realize their distances, since a cheaper directed walk to the end would shorten to a directed path. Thus the diagonal pairs $u_iv_i$ occupy levels $i-1$.

At each cut between levels $j$ and $j+1$, $0\le j<t-1$, exactly one path matching edge crosses. Write $s_j$ for the number of other matching edges crossing. Let $C_j,L_j$ be the sets of columns and rows of level at most $j$, and $p=\lvert L\rvert-n$. Counting matched endpoints gives

$$
\lvert C_j\rvert-\lvert L_j\rvert=1+s_j-(p+1)=s_j-p.
$$

**Repeat for any maximum matching.** Let $x_j$ count edges of $F$ crossing the cut, $y_j$ its free columns in $C_j$ and $z_j$ its free rows outside $L_j$, where $F$ is any maximum matching. All crossings go from a high row to a low column. Since $F$ has $p$ free rows, the same difference of endpoint counts is $x_j+y_j-(p-z_j)$. Hence

$$
x_j+y_j+z_j=s_j.
\tag{2}
$$

When $s_j=0$ the cut is closed to every maximum matching. No column on the low side or row on the high side can be free in such a matching.

**Force the diagonals.** Put $q=n-t$. Mark the two extreme levels and both endpoint levels of every off-path matching edge. There are at most $2+2q$ marked levels. Every unmarked level contains exactly its two path vertices, since all free vertices and off-path endpoints are marked.

Its two adjacent cuts have $s_j=0$. Equation (2) forces both vertices to be matched and prevents either partner from leaving this level. Thus its diagonal is forced. There are at least $t-2-2q=n-3q-2$ such diagonals. This also proves the vacuous cases $t=1,2$.

**Use the bound.** For a witness, $q\le h=c-1$. Thus at most $3h+2$ edges in any maximum matching can be nonforced. We next recover a witness by guessing only its allowed but nonforced edges.

**Identify the flexible part.** Compute one maximum matching $F$, all allowed edges $A$, and the forced edges $D$. Equivalently $D$ consists of the edges of $F$ isolated as two-vertex components of $(V,A)$.

A nonforced edge of $F$ must have an endpoint rematched in another maximum matching, since otherwise both ends could be matched to each other. Let $B=F\setminus D$ and $S=V(B)$.

**1. Test the bound.** Reject the strict-drop test if $\lvert B\rvert>3h+2$ by the lemma. Otherwise $\lvert S\rvert\le6h+4$.

**2. Keep representatives.** Every edge of $A\setminus D$ meets $S$. Edges incident with vertices free in $F$ are all allowed, have their other endpoint in $S$, and no two such vertices are adjacent. Group the free vertices by their neighborhoods in $S$. For purposes of the next enumeration keep $\lvert S\rvert$ representatives per nonempty type. There are at most $\lvert S\rvert2^{\lvert S\rvert}$ representatives. Their permutations preserve the whole graph.

**3. Enumerate flexible choices.** Enumerate matchings $J$ of $A\setminus D$ on the retained vertices and $S$. The intended value is $M\cap(A\setminus D)$. At most $\lvert S\rvert$ free representatives are ever needed. Compute $p_J=\max_{F'\text{ maximum}} \lvert J\cap F'\rvert$ by weighted matching in the full graph.

**4. Complete at minimum cost.** Delete the ends of $J$ and all edges of $A\setminus D$. Find a matching of **exactly** $n-1-\lvert J\rvert$ edges minimizing the number $z$ of edges from $D$, rejecting infeasible sizes. Accept if $p_J+z\le h$.

**Correctness.** Every remaining edge outside $D$ is forbidden in every maximum matching. Every forced edge occurs in all of them. For any completion with $z$ forced edges the maximum overlap in (1) is therefore exactly $p_J+z$. Minimizing $z$ cannot remove a better completion.

Every witness appears up to a permutation of free vertices with identical neighborhoods. At most $\lvert S\rvert$ of them are needed for $J$, and the completion still uses the full remaining graph. Conversely, an accepted completion has size $n-1$ and score at most $h$, so it witnesses a strict drop.

**Cost.** The search has at most $2^{O(c^2)}$ branches, for instance by assigning each of $O(c)$ core vertices a partner or none among $2^{O(c)}$ possibilities. The rest is polynomial with absolute exponent. For the full minimum use the size lemma and the small kernel of §2. The cut argument explains why choosing arbitrary outside edges as independent clique variables cannot yield W[1]-hardness on bipartite graphs unless FPT = W[1].

For the linear bound at $c=1$, use the peeling procedure directly. The implementation uses a uniform weighted matching routine. For a conventional worst-case polynomial factor in the FPT routine, even $m+1$ separate allowance tests and a cubic general weighted matcher give $2^{O(c^2)}(m+1)N^3$ for the one-below-maximum test. The bounded-cover enumeration for smaller sizes has its own larger parameter factor.

## 4. General matching, including blossoms

### 4.1 Exact answer at one

**Proposition (forbidden edges).** Let $G$ be a finite simple graph of matching number $n\ge1$ and let $H$ be the spanning graph of edges occurring in no maximum matching. Let $R(G)$ be the greatest shortest augmentation cost, measured in new edges, over all matchings of size $n-1$. Then

$$
R(G)=n\quad\Longleftrightarrow\quad\nu(H)=n-1.
$$

**Proof.** By (1) at $h=0$, a matching of size $n-1$ has cost $n$ exactly when all its edges belong to $H$. A matching of size $n$ in $H$ is impossible because it would be maximum in $G$. This proves the equivalence.

**Cost and scope.** Computing $n$, testing each edge and finding a maximum matching in $H$ takes at most $m+2$ polynomial matching computations. This covers unbounded deficiency and planar graphs.

If a graph on $2n$ vertices has a PM and $M$ is a matching of $n-1$ forbidden edges, the union of $M$ with any PM is one Hamiltonian alternating path. An augmenting component must already use all $n$ new edges, leaving no vertices for anything else. This rules out the suggested fixed-one NP-completeness unless P = NP.

**A leafless example.** For the smallest leafless PM example take the four-vertex path $0,1,2,3$ plus $02,13$. Its middle edge is forbidden, both outside edges of the path give a PM, and $\ell(\{12\})=2$. There is no degree-one vertex. Two vertices cannot exhibit this phenomenon. This graph has two additional same-parity chords relative to the path. The next calculation explains why they leave its cost unchanged.

### 4.2 Exactly what two same-parity chords can do

Use one-based pairs $a_i=v_{2i-2}$ and $b_i=v_{2i-1}$ on the path of $t$ pairs. The matching is $b_i a_{i+1}$ for $i<t$. An extra $a_i b_j$ with $j>i$ is always a shortcut.

A single same-parity chord alone gives none. A PM using an $aa$ edge must balance it with a $bb$ edge.

On the path with just $a_i a_j$ and $b_k b_l$ added, $i<j$ and $k<l$, the exact saving from cost $t$ is

$$
\begin{cases}
(k-i)+(l-j),& i\le k<j\le l,\\
0,&\text{otherwise}.
\end{cases}
$$

**Check the order of the ends.** A PM using either chord must use both. Deleting the four chord ends from the path leaves even runs precisely when their increasing order alternates $a,b,a,b$, starting on $a$. This is the displayed condition. The remaining runs have unique PMs.

**Trace the augmentation.** Equivalently, go forward through $a_i$, jump to $a_j$, run backward through $b_k$, jump to $b_l$ and finish forward. The skipped matched edges are exactly the two intervals of lengths $k-i,l-j$.

Equality $k=i,l=j$ gives another full-length path. This proves the formula by §2 and proves a sufficient obstruction in every supergraph.

**Counterexample with more chords.** On $0,\ldots,7$ add $02,14,37$ to the path, with $M=\{12,34,56\}$. There is no forward jump, and the sole same-parity pair fails the shortcut condition. Yet $0,2,1,4,3,7$ is augmenting with cost three.

**Minimality.** This example is order-minimal for failure of the pair test with no forward jump. A shorter augmentation on at most six vertices can have at most two new edges. A direct edge is a forward jump. With two new edges, either both go across parity and a forward jump is needed, or the two same-parity chords suffice.

The enumeration in [audit_extra.py](audit_extra.py) also checks minimality. To decide in a larger graph with many chords use §4.1, or (1) for a specified matching.

### 4.3 The flexible part is unbounded already at two

**Proposition (the flexible family).** For every integer $t\ge3$ there is a planar nonbipartite graph on $2(t+1)$ vertices with exactly $t$ perfect matchings (PMs). Every edge belongs to some PM and a matching $M$ of size $t$ shares exactly one edge with each PM. Thus for $n=t+1$ the greatest shortest augmentation cost among size-$n-1$ matchings is $n-1$.

**Construct the family.** A SAT search suggested this family, formalized in [`FlexibleFamily.lean`](lean/FlexibleFamily.lean). Start with the path $a_1,b_1,\ldots,a_t,b_t$ and add two vertices $x,y$ and precisely the following edges.

$$
\begin{array}{ll}
a_i a_{i+2}&1\le i\le t-2,\\
b_i a_{i+2}&2\le i\le t-2,\\
xy,\ xb_t,\ yb_{t-1},\ ya_{t-1}.&
\end{array}
$$

Set $M=\{b_i a_{i+1}\mid1\le i<t\}\cup\{xy\}$. There are $n=t+1$ pairs in a PM. The five-cycle through $a_1,b_1,a_2,b_2,a_3$ certifies non-bipartiteness.

**Draw the graph.** For a plane drawing start with an auxiliary triangular strip on the $a$ vertices formed by gluing the triangle on $a_i,a_{i+1},a_{i+2}$ along its first edge to the preceding triangle, with all vertices on the outer face. Place $b_i$ inside triangle $i$ for $i\le t-2$ and join it to its required corners.

Beyond the final exposed edge $a_{t-1}a_t$ put a triangle with third vertex $b_{t-1}$. Across its edge $a_{t-1}b_{t-1}$ add a triangle with third vertex $y$. Attach the path $y,x,b_t,a_t$ around the outside along the side through $b_{t-1}$. Delete the auxiliary consecutive $aa$ edges.

**Enumerate the PMs.** The choice at $x$ and then at $y$ determines which edges between two $a$ vertices are possible.

* If $xy$ is used, no $aa$ edge is possible by counting. The $b_i$ can use only $a_j$ with $j\ge i$, forcing the diagonal PM on the path.
* Otherwise $xb_t$ is used. With $ya_{t-1}$ the remaining shores have equal size. Thus there is no $aa$ edge, $b_{t-1}$ takes $a_t$ and the rest is diagonal.
* With $yb_{t-1}$ exactly one $aa$ edge is required. If it is $a_i a_{i+2}$, the earlier rows force their diagonals in increasing order. Then $b_i$ takes $a_{i+1}$, since the other possible neighbors are occupied. Each $b_j$, $i<j\le t-2$, must take $a_{j+2}$ successively. These edges exist even for $i=1$.

**Compute the score.** Every displayed choice works, giving $1+1+(t-2)=t$ PMs. Their union covers every edge, and each PM contains exactly one edge of $M$. Thus $\ell(M)=n-1$, and no size-$n-1$ matching can do better since every edge is allowed.

In fact each edge of $M$ is selected by its own PM. No two can be selected together. Consequently even the number of individually allowed edges **in the witness** is unbounded at $c=2$. This defeats both the bipartite bound and an attempted enumeration of only $O(c)$ individually allowed witness edges.

### 4.4 Other approaches at higher co-budgets

**An additional tractable parameter.** Steps 2–4 of §3.2 work unchanged on *any* graph if we parameterize by $p=n-\lvert D\rvert$, the number of nonforced pairs in one maximum matching. Free vertices are independent even in general graphs, and the twin and overlap arguments use no coloring.

Compute $S$ directly without the bipartite rejection rule in step 1. The resulting time for the strict-drop question is $2^{O(p^2)}N^{O(1)}$. For the full size threshold this gives FPT in $p+c$ using §2. The family above has $p=n$ at $c=2$, so this alone does not settle the co-budget question.

**A conflict formulation.** An exact finite formulation puts a Boolean variable on each edge, imposes matching constraints and size $n-1$, and forbids selecting every edge of each $c$-matching $T$ for which $\nu(G-V(T))=n-c$. This is equivalent to (1) because any $c$ common edges extend to a maximum matching and conversely.

At $c=2$ these are pair conflicts plus the cardinality constraint. The cardinality constraint prevents concluding tractability from 2-SAT. For any fixed $c$ the list is polynomial, but solving it is a separate question. Alternatively one can generate a violated constraint by weighted matching. These formulations alone establish neither tractability nor hardness.

**A nonunique residual witness.** Guessing the $q$ exterior edges does yield a residual forbidden-edge instance at co-budget one. However, the residual witness is not uniquely determined. On the path $0,\ldots,5$ with extra edges $13,24$, the unique PM is $01,23,45$. Both $\{12,34\}$ and $\{13,24\}$ are forbidden-edge matchings exposing $0,5$.

Uniqueness of the PM follows from the leaves. Restoring exterior endpoints requires a fresh global test, as even the bipartite $C_8$ shows. The Hamiltonian path approach to hardness at one is resolved by §4.1.

The [later XP algorithm](../top_end_c3/report.md) uses a bounded-width chain and simultaneous localization. Its polynomial exponent depends on $c$. Fixed-parameter tractability in $c$ remains open here.

## 5. Independent sets on bipartite graphs

Write $\gamma_r$ for the minimum size of a locally optimal independent set at radius $r$, Manlove's $\beta^-_{0,r}$, and put $r=\alpha-c$. Compute $\alpha=N-\nu(G)$ by König's theorem. The larger shore is independent, so $\alpha\ge N/2$. If $\alpha<2c$, then $N<4c$ and exhaustive search is FPT. In what follows $\alpha\ge2c$, so $r\ge c$. The answer for $b\ge\alpha$ is automatic.

We will list candidates for the minimum and test whether any survives all local improvements. The distinction matters for the parameterized classification. To disprove the existence of a small local optimum, it suffices to give one short improvement for each candidate.

### 5.1 Hall tests and a short candidate list

**Complete a shore.** For a maximal independent set $I$ and an orientation $(X,Y)$ of the shores put

$$
\begin{aligned}
S&=I\cap X,\\
I(S)&=S\cup(Y\setminus N(S)),\\
d(S)&=\lvert S\rvert-\lvert N(S)\rvert.
\end{aligned}
$$

Maximality gives $I=I(S)$. Counting both shores yields $\lvert I\rvert=\lvert Y\rvert+d(S)$. Every local optimum at positive radius is maximal, since a vertex with no neighbor in $I$ could be added at cost one.

**Test a one-sided change.** An improvement exists using at most $r$ new vertices exactly when on **one** of the shores there is a set $W\subseteq X\setminus S$, $\lvert W\rvert\le r$, with $\lvert N(W)\cap I\rvert<\lvert W\rvert$. Indeed one may insert $W$ and delete its neighbors in $I$.

Conversely split the new vertices of any improvement by shore. Their required deletions are on opposite shores, so at least one side gains.

By Hall's theorem this test is equivalent to checking saturation into $I\cap Y$ of every $\min(r,\lvert X\setminus S\rvert)$-subset. A failed saturation gives a Hall violator within the tested subset. Conversely every smaller violator extends to a tested subset, which cannot be saturated either.

**Bound the smaller intersection.** If $I$ is locally optimal but smaller than $\alpha$, comparison with a maximum independent set gives a one-sided improvement without the radius bound. Its new side has at least $r+1$ vertices. Orient that side as $X$. Then $\lvert S\rvert\le \lvert X\rvert-r-1\le c-1$.

Also any nonmaximum local optimum has size at least $r$, since otherwise any $\lvert I\rvert+1$ elements of a maximum set would suffice.

**First algorithm.** A first XP algorithm tries both shores, all small $S$, and the Hall tests. Each Hall test omits at most $c$ vertices, since each shore is independent.

To replace the XP enumeration of all small row sets by a list bounded in terms of $c$, we need to compare a candidate with changes involving both additions and deletions on its row shore.

**Lemma (local score).** Let $G$ be a finite bipartite graph with shores $X,Y$ and independence number $\alpha$. Take $r=\alpha-c$ with $1\le c\le r$. Suppose an independent set $I$ admits no larger independent set with at most $r$ new vertices, and $S=I\cap X$ has size at most $c-1$. For $T\subseteq X$ put $d(T)=\lvert T\rvert-\lvert N(T)\rvert$. Then every $W\subseteq X$ satisfies

$$
d(W)\le d(S)\quad\text{if }\lvert W\setminus S\rvert\le r.
\tag{3}
$$

**Proof.** The neighborhood size is submodular, so $d$ is supermodular. We bound the union and intersection separately.

**Union.** Changing to $I(S\cup W)$ adds at most $r$ new vertices, so local optimality gives $d(S\cup W)\le d(S)$.

**Intersection.** For any $T\subseteq S$, $d(T)>d(S)$ would permit removing $S\setminus T$ and inserting just $\lvert S\setminus T\rvert+1\le c\le r$ newly available neighbors. Hence $d(S\cap W)\le d(S)$.

Adding the two bounds gives $d(S\cup W)+d(S\cap W)\le2d(S)$. Supermodularity bounds $d(S)+d(W)$ by the same left side, proving (3).

**Choose blocks.** Set $q=\lvert X\rvert-r$. Skip the orientation if $q\le0$. If $\lvert X\rvert\ge cq$, take $c$ disjoint blocks of size $q$. Otherwise $\lvert X\rvert<cq\le c^2$, so enumerate all $q$-subsets of $X$. Some block $Z$ avoids $S$, by $\lvert S\rvert<c$ in the first case and $\lvert S\rvert\le r$ in the second.

**Optimize on a block complement.** For each block compute a minimum-cardinality maximizer $T$ of $d$ in $X\setminus Z$. This is a closure cut. Use profit $N$ per selected row, cost $N+1$ per selected neighboring column, and implications from a row to every neighbor. The score is $(N+1)d(T)-\lvert T\rvert$.

A source arc for each profit, a sink arc for each cost and implication capacities greater than total profit implement the maximization.

**Preserve the size.** For a block $Z$ avoiding $S$, the complement has size $r$. Thus $S$ is a maximizer by (3). Supermodularity closes the maximizers under intersection, so $T\cap S$ is another maximizer. Minimality of $\lvert T\rvert$ forces $T\subseteq S$ and $d(T)=d(S)$. The candidate $I(T)$ has exactly the required size.

**Preserve local optimality.** An improvement adding $W$ on $X$ would have $d(T\cup W)>d(S)$ with $\lvert (T\cup W)\setminus S\rvert\le r$, contrary to (3).

An improvement on $Y$ removes a subset of $T$. Complete the remaining rows $T'\subseteq T$ with all available columns. The improvement would give $d(T')>d(S)$ even though $T'\subseteq S$, again contradicting (3). The list therefore preserves **every attainable nonmaximum local optimum size**.

**Test the list.** Check the candidates with $\lvert T\rvert\le c-1$ on both shores and include $\alpha$ as fallback. The number of blocks, and hence the list size, depends only on $c$.

At $c=1$ the only possible candidate in either orientation is the entire opposite shore. For instance $K_{2,1}$ has a one-vertex optimum at $r=1$, whereas two disjoint edges have none below two.

### 5.2 Hardness has the complementary sign

**Proposition (complement of Clique).** Given a simple graph $H$ and $3\le k\le\lvert V(H)\rvert$, one can construct in polynomial time a bipartite graph $G$, a budget $b$ and a co-budget $c=k+\binom{k}{2}$ such that $H$ has no $k$-clique exactly when $G$ has an independent set of size at most $b$ with no larger independent set using at most $\alpha(G)-c$ new vertices.

**Proof.** We force a unique candidate below the size threshold. A clique will give a short improvement of that candidate. In the reverse direction the omitted vertices in any short improvement will identify a clique.

**Build the shores.** Set $d=k+1$. The excluded Clique cases are decidable directly. Pad $H$ with isolated vertices to $v=\max\{\lvert V(H)\rvert,2c+d+1\}$ vertices. Construct the two shores of $G$ from this padded graph.

* The shore $X$ has one label per vertex and one private vertex $p_e$ per edge of $H$. Write $a=v+\lvert E(H)\rvert$.
* The shore $Y$ has one vertex $y_e$ adjacent to $p_e$ and the two endpoint labels of $e$ for each edge, together with $v-d$ vertices complete to $X$.

**Force the candidate.** The edge vertices match to their private vertices and the universal vertices to distinct labels. Thus $\alpha=a$ and $\lvert Y\rvert=a-d$. Take $b=a-d$ and $r=a-c$.

A local optimum of size at most $b$ must have $\lvert I\cap X\rvert\le c-1$, because the larger set $X$ would otherwise improve it within radius.

If this intersection is nonempty, none of the universal vertices can be used. Then $\lvert I\rvert\le c-1+\lvert E(H)\rvert<a-c=r$, impossible. With no row at all, maximality forces $I=Y$.

**Count the omissions.** A violation for $Y$ consists of $W\subseteq X$ with $1\le\lvert W\rvert\le a-c$ and $\lvert N(W)\rvert<\lvert W\rvert$. Put $B=X\setminus W$, $z=\lvert B\rvert\ge c$, and let $p$ count the edges whose two labels and private vertex all lie in $B$. Every universal vertex sees $W$, so

$$
a-d-p<a-z\quad\Longleftrightarrow\quad z-p\le k.
$$

**Recover the clique.** If $s$ labels are in $B$, every counted edge also uses a different private vertex of $B$. Thus $s\le z-p$ and $p\le\binom{s}{2}$. Consequently

$$
\begin{aligned}
k+\binom{k}{2}&\le z\le k+p\\
&\le k+\binom{s}{2}\le k+\binom{k}{2}.
\end{aligned}
$$

Equality forces $s=k$ and all pairs present, giving a $k$-clique. The isolated padding vertices cannot belong to it.

**Construct the violation.** Conversely, a clique gives exactly such a set $B$ consisting of its labels and private edge vertices. Its complement is nonempty by padding, has size $a-c$ and violates Hall's condition because $z-p=k$. Therefore

$$
\gamma_{\alpha-c}\le b\quad\Longleftrightarrow\quad H\text{ has no }k\text{-clique}.
$$

The private vertices matter. Without charging one new vertex per rewarded edge, a larger dense subgraph could satisfy the count. This is a polynomial and parameterized reduction, proving coNP-hardness and co-W[1]-hardness. It also rules out FPT unless FPT = W[1].

When $c$ is part of the input, taking $c=\alpha-1$ independently gives NP-hardness by ordinary bipartite independent domination. Guessing $I$ and universally excluding a short improvement gives the $\Sigma_2^P$ upper bound.

### 5.3 Membership in co-W[1]

We give a reduction of the **complement** to Clique. For each of the boundedly many eligible candidates of §5.1, one must certify a short Hall violation on one of two shores. Discard candidates above $b$ or below $r$ first. We can branch over the orientations for all candidates at parameter-only cost.

**Measure the deficiency of one test.** Fix one test with new vertices $P$ on one shore and old vertices $Q$ on the other. Let $F$ be a maximum matching in this incidence graph. Write $d=\lvert P\rvert-\lvert F\rvert$. If $d=0$ there is no violation. Otherwise $d\le\alpha-\lvert I\rvert\le c$. Indeed a maximum deficiency $d$ can be gained by inserting rows and deleting neighbors, as also seen in the following construction.

**Restrict to the deficient part.** From all unmatched rows close under going to any neighbor and then to its matched row. All reached columns are matched by maximal cardinality of $F$, since reaching a free column gives an augmenting path. Write $U$ for the reached rows. They see precisely $\lvert U\rvert-d$ columns.

Each row outside $U$ has its own distinct matched column outside $N(U)$. Intersecting any Hall violator with $U$ therefore preserves a strict violation and never increases its size.

If $\lvert U\rvert\le r$, use $U$ itself. Otherwise set $q=\lvert U\rvert-r\in[1,c]$ and $k=d-1$.

For a matched row $u\in U$ let $D_u$ be the neighbors in $U$ of its matched column, including $u$. For $B\subseteq U$ define

$$
\begin{aligned}
\partial B&=\{u\in B\mid u\text{ unmatched}\\
&\qquad\text{or }D_u\not\subseteq B\},\\
f(B)&=\lvert\partial B\rvert.
\end{aligned}
$$

The unmatched clause takes precedence when $D_u$ is undefined. A column disappears on removing $B$ exactly when its matched row belongs to $B$ and all its neighbors in $U$ lie in $B$. Thus $\lvert B\rvert-f(B)$ columns disappear. Subtracting this number from $\lvert U\rvert-d$ shows that $U\setminus B$ is a short violator exactly when

$$
\lvert B\rvert\ge q,\qquad f(B)\le k.
\tag{4}
$$

In particular $B=U$ cannot be a false positive since $f(U)=d>k$. The function $f$ is submodular since it is cardinality minus a sum of indicators $[D_u\subseteq B]$ over matched rows, each supermodular.

**Generate small pieces.** For each seed $u$ start with requirement $A=\{u\}$. Compute the inclusion-largest minimizer $B$ of $f$ among supersets of $A$. It is unique by closure under union, and obtainable by a cut minimizing $(\lvert U\rvert+1)f(B)-\lvert B\rvert$.

Split each $u$ into an input and an output, charge $\lvert U\rvert+1$ on the arc from input to output, and add infinite arcs from its output to the inputs in $D_u$, or to the sink when unmatched.

Put unit arcs from the source to all inputs, forcing $A$ by infinite capacity instead. Infinite means larger than all finite capacities combined. The source-side inputs form $B$, and an input in $B$ pays exactly when in $\partial B$.

**Branch on the boundary.** Discard minima above $k$. Record each remaining $(B,\partial B)$. For each matched $x\in\partial B$, recurse requiring $B\cup D_x$. The requirement strictly enlarges $B$. If the minimum stayed fixed, the larger solution would contradict the choice of the largest minimizer. Stop at cost $k$. This yields at most $\lvert U\rvert(k+1)^{k+1}$ records up to a constant factor, in FPT time.

**Cover a feasible set.** If (4) holds choose an inclusion-maximal feasible $B^*$. For any requirement $A\subseteq B^*$ the returned minimum satisfies $B\subseteq B^*$. Indeed $f(B\cap B^*)\ge f(B)$, so submodularity gives $f(B\cup B^*)\le f(B^*)$ and maximality gives containment.

If $\partial B\not\subseteq\partial B^*$, pick $x$ in the difference. It is matched with $D_x\subseteq B^*$, so the corresponding branch stays inside $B^*$. Its cost must increase and cannot exceed $k$.

Thus for **each** seed in $B^*$ some record covers it with boundary inside $\partial B^*$.

**Characterize the bounded unions.** It follows that (4) holds exactly when at most $q$ records have union size at least $q$ and boundary-union size at most $k$.

For necessity choose records for $q$ distinct seeds. For sufficiency use $\partial(\bigcup B_i)\subseteq\bigcup\partial B_i$.

A single large record is immediate success. All remaining records have fewer than $q$ elements.

**Encode a test by Clique.** Guess the number of records, their sizes, their boundary positions in sorted order and the equality pattern of all positions. There are fewer than $q^2$ positions per test unless it was already decided. Retain patterns with at least $q$ distinct elements and at most $k$ distinct boundary elements.

Give each record slot a color class of matching records. Join two differently colored choices exactly when all cross-slot equalities and inequalities agree with the pattern. Intra-slot equalities are checked locally. A multicolored clique realizes the pattern, and every certificate gives one.

**Combine tests.** For the bounded conjunction of tests use disjoint palettes and complete joins across tests. For alternatives, pad to a common parameter-bounded target of at least two with singleton colors, then take disjoint union. Trivial branches are decided directly.

**Cost.** Construction size and time are $g(c)N^{O(1)}$. This proves W[1] membership of the complement, completing the classification.

## 6. Interpretation and limits

The fixed-co-budget and fixed-radius directions behave differently. Even when the radius-three PM instances are hard, a near-spanning shortest augmentation on a bipartite graph forces a small set of nonforced maximum-matching pairs. No bound on the ambient number of isolated or unmatched vertices is required.

At a general-graph co-budget of one the overlap test is exact and needs no order reconstruction. The family in §4.3 shows why an argument that merely counts individually available edges cannot settle the next case.

For independent sets the search for a candidate can be compressed using supermodularity. The obstacle is certifying that no short Hall violation exists. The hardness construction makes this distinction explicit by leaving exactly one possible local optimum below the size threshold.

In particular an unqualified NP-completeness assertion for the full input-co-budget independent-set decision would imply NP = coNP. This does not affect the NP-complete fixed-radius-one slice.

### Correspondence with Lean 4

The [formal companion](lean/README.md) records **200 theorems** in 19 proof modules and a separate query module. The [saved audit](lean/audit.log) and [replay record](lean/replay.log) describe the checks. They are independent of the Python and SAT experiments.

* For general matching, [`TopEnd.strictDrop`](lean/Overlap.lean#L150) identifies strict drop with $r<R$ at any natural radius. For $n>0$, [`TopEnd.generalOne`](lean/GeneralTop.lean#L36) gives the forbidden-edge criterion. The general Lean cost uses $n+1$ when no augmentation exists. The exposition uses infinity and both conventions accept maximum matchings at the radii considered.

* For bipartite matching, [`TopBip.forcedBound`](lean/BipartiteFPT.lean#L112) applies to a valid matching of size $n-1$ and cost $t=k+1$, and any valid maximum matching. The lower bound uses natural subtraction. The [level convention](lean/README.md) for matched columns differs at the upper cutoff.

* For $t\ge3$, [the flexible family](lean/FlexibleFamily.lean#L194) has the PM enumeration in §4.3. The [overlap proof](lean/FlexibleFamily.lean#L227) gives one common edge per PM, and [`TopEnd.Line.fanR`](lean/FlexibleFamily.lean#L270) gives $R=t=n-1$. The plane drawing is an argument in the report.

* For $\alpha=r+c$ and $c\le r$, [`TopIS.candidates`](lean/Candidates.lean#L143) preserves every nonmaximum local optimum size in one orientation. For a simple source graph with $3\le k\le\lvert V(H)\rvert$, [`TopIS.Reduction.complementClique`](lean/ComplementClique.lean#L79) gives the equivalence with **absence** of a clique.

* With a maximum matching of positive row deficiency, [`TopIS.hallCertificates`](lean/BipartiteIS.lean#L145) proves the bounded-union certificate. The conversion to multicolored Clique, running times, complexity classes and external hardness inputs are supplied by the report.

## 7. Reproduction and scope of the checks

Run from this directory with Python 3.12 and [the pinned packages](requirements.txt). The recorded runs used CPython 3.12.13, NetworkX 3.7 and python-sat 1.9.dev27, with the existing dependency directory on the import path read-only. No sibling source, build or audit is required.

In a configured environment run the following, with assertions enabled.

~~~sh
python -B -u verify.py
python -B -u verify.py general
python -B -u verify.py bip
python -B -u audit_extra.py
python -B -u separators.py
python -B -u sat.py
python -B -u examples.py
python -B -u probe.py > probe.log
python -B -u -c "from probe import probe; probe(6,1,5); probe(7,1,6); probe(8,1,7)" > probe_more.log
python -B -u transfers.py
python -B check_logs.py
~~~

Use UTF-8 redirection, for example PowerShell 7. The two probe logs are inputs to the last check. Discovery can produce different example graphs under another solver version. The explicit family in §4.3 does not depend on a particular search trace.

### Enumeration

[algorithms.py](algorithms.py) implements the decision procedures. [verify.py](verify.py) independently enumerates matchings by including or skipping edges, then runs depth-first search from every free vertex with a visited bit mask, returning along the forced matched edge after each nonterminal new edge.

It enumerates independent sets and compares each with **all** feasible sets of size one larger. This is a different oracle from the cut-based candidate generator.

All admissible co-budgets are tested, including small matching numbers. Computing the optimum tests every threshold by monotonicity.

| Saved run | Scope |
|---|---|
| [general.log](general.log) | All labeled simple graphs on 0 through 6 vertices |
| [verify.log](verify.log) | All 1,253 unlabeled graphs through order 7, 810 seeded graphs, five additional deficiency-100 twin families and 1,596 isolated chord-pair cases |
| [bip.log](bip.log) | All labeled bipartite matrices of dimensions $1\times5$, $2\times5$, $3\times4$, $3\times5$ and $4\times4$ |

The remaining checks focus on individual parts of the algorithms.

| Saved run | Scope |
| --- | --- |
| [audit_extra.log](audit_extra.log) | Heavy matching checks on all 507 ordered-shore isomorphism representatives for $3\times5$ and $4\times4$ combined, 284 general nonforced-pair thresholds through order six, minimal multi-chord obstruction and capped-twin controls |
| [separators.log](separators.log) | 22,584 one-sided Hall comparisons across 5,384 graphs, covering every $3\times3$, $4\times2$ and $4\times3$ matrix and 520 seeded cases |
| [examples.log](examples.log) | Explicit planar family through $t=24$ at selected values, small two-solver controls, four- and eight-vertex counterexamples and high-deficiency tests |

The first three runs together contain **139,387 graph visits**, **4,723,629 matching visits**, 1,562,796 reconstructions from shortest-path exteriors and 396,008 independent-set threshold checks. Counts include overlaps across suites.

Large seeded graphs above order 12 skip independent-set enumeration. The two largest labeled matrix suites run the peeling, distance and independent-set tests on every matrix, with the heavier FPT and small-number checks by symmetry in [audit_extra.py](audit_extra.py). Weighted exact-size comparisons are sampled in the main suites.

The extra run checks all required small-number branches on its representatives.

[separators.py](separators.py) generates the cut records and checks their bounded unions directly against Hall. The conversion of equality patterns to Clique is proved in §5.3. The code tests the union characterization directly.

### SAT and controls

**Matching encoding.** [sat.py](sat.py) uses both CaDiCaL 1.9.5 and Glucose 4. In the matching encoding each vertex selects exactly one incident edge or its free flag. An at-most-$b$ bound imposes the size constraint.

For every simple odd path of length at most $2r-1$, forbid the conjunction of its two free flags and its even-numbered edges. Matching constraints already force the other edges absent. Reversal duplicates are suppressed.

There is **no prescribed matching, free pair or bipartition**. The CNF is exact for general graphs. Every returned matching in the direct comparison suite is checked against the simple-path oracle.

**Independent-set encoding.** The independent-set master selects any independent set of size at most $b$, with valid domination and larger-shore cuts. When a shore has size above $b$, it must differ by more than $r$ additions. A second SAT instance asks for any larger independent set with at most $r$ additions.

Given a violation with added set $S$, either a future candidate uses a vertex of $S$ or it must contain at least $\lvert S\rvert$ neighbors of $S$. Otherwise $S$ itself improves it.

These valid cuts eliminate the current candidate, so the finite search is complete. Both SAT engines run both roles.

**Unrestricted comparisons.** [sat.log](sat.log) records, **per engine**, 1,315 matching graphs including 1,179 non-bipartite graphs, 1,261 YES and 2,574 NO threshold results, 119,080 path clauses, 826 independent-set controls, and 115 reduction instances with 72 YES and 43 NO. These include clique-free dense bipartite source graphs, cliques, empty graphs and seeded graphs at $k=3,4,5$.

**Transfers.** [transfers.log](transfers.log) checks both engines on all 1,024 labeled five-vertex graphs as Clique inputs at $k=3$, on size and radius transfers with and without a disjoint $K_4$, and on the graphs obtained in the discovery runs. Input-radius-one and radius-three tests check the co-budget substitutions. Existing published or sibling hardness proofs are invoked as inputs. No new fixed-$c$ matching hardness gadget is asserted.

**Discovery runs.** [probe.py](probe.py), [probe.log](probe.log) and [probe_more.log](probe_more.log) are exploratory. They deliberately fix a path and an off-path edge while **synthesizing** graphs, require PM certificates for selected matching edges and block PMs with excessive overlap by weighted optimization. The unrestricted SAT tests of the synthesized instances and of §4.3 are separate.

[check_logs.py](check_logs.py) compares the saved solver summaries, checks enumeration totals and validates local references. Use the log names in the table when redirecting fresh runs. The [saved consistency check](check_logs.log) also reads the bibliographic CSV files.

All correctness claims above rest on proofs. Finite agreement cannot establish hardness, exclude every other algorithm, or certify novelty.
