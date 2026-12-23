# The top of the matching and independence hierarchies

For matchings on **every bipartite graph**, the problem is fixed-parameter tractable in the co-budget $c$. The key bound is global. If a witness exists, all but at most $3(c-1)+2$ edges of any maximum matching belong to **every** maximum matching. This leaves a small part on which it matters which edges can occur together.

On **general graphs**, §4 gives a polynomial-time test for $c=1$ at arbitrary deficiency. The planar family in §4.3 shows why counting individually allowed edges fails at $c=2$. Later reports give polynomial-time algorithms for [$c=2$](../top_end_general/report.md) and for [every fixed $c\ge1$](../top_end_c3/report.md).

For **independent sets on bipartite graphs**, the answer is **co-W[1]-complete** in $c$ and polynomial for each fixed $c$. The complement is important. A clique gives a *short improvement* that rules out a proposed local optimum.

The [Lean 4 proofs](lean/README.md) cover the matching criteria, the enumeration of perfect matchings in §4.3 and the independent-set reduction. The table includes the later results on general graphs. Running times and complexity classifications are outside Lean. No priority is claimed. [Literature and source checks](literature.md) · [Reproduction and logs](#7-reproduction-and-scope-of-the-checks).

## 1. Classification and conventions

All graphs are finite, simple and undirected. Write $N=|V|$, $m=|E|$, $n=\nu(G)$ for the matching number, $\delta=N-2n$, and $\alpha=\alpha(G)$. PM means perfect matching. Take $1\le c\le n-1$ for matchings and $1\le c\le\alpha-1$ for independent sets. In both cases the decision asks whether the **minimum size** of a local optimum is at most an input $b$. At $c=0$ the answer is just comparison with the global optimum. We state some lemmas also for radius zero, where every feasible set is locally optimal.

| Object and class | $c=1$ | Each fixed $c\ge2$ | Parameter $c$ | Unrestricted input $c$ |
|---|---|---|---|---|
| Matching, balanced bipartite PM | **PROVED** linear | **PROVED** P | **PROVED** FPT | **PROVED** NP-complete¹ |
| Matching, arbitrary bipartite | **PROVED** linear for strict drop, linear for size decision given $n$ | **PROVED** P | **PROVED** FPT | **PROVED** NP-complete |
| Matching, general graphs, with or without PM | **PROVED** P | **PROVED** P | **PROVED** XP | **PROVED** NP-complete¹ |
| Matching, planar general graphs | **PROVED** P | **PROVED** P | **PROVED** XP | NP-complete without the PM promise², PM case left open here |
| Independent set, bipartite | **PROVED** P | **PROVED** P | **PROVED** co-W[1]-complete, XP | **PROVED** NP-hard and coNP-hard, in $\Sigma_2^P$. Exact level open here |

¹ For the PM case use the [existing fixed-radius theorem](../matching_note.md) at radius 3 and $b=n-1$ on its unbounded hard instances, mapping $c=n-3$. General includes bipartite. If a genuinely non-bipartite instance is required, add a disjoint $K_4$, add two to $b$ and recompute $c$ at the same radius. Every maximal matching of $K_4$ is perfect and the minima add over components.

² At $c=n-1$ the problem is minimum maximal matching. [Yannakakis and Gavril](https://doi.org/10.1137/0138030) give hardness on bipartite and on planar graphs. The same padding works for a required odd cycle. These input transformations do not bound $c$. Finitely small exceptional matching numbers can be handled directly. In the unpromised bipartite row, computing $n$ first is polynomial. The distinction about linear time matters when the input contains $b$ but omits $n$.

### The replacement rule

I checked [Manlove, Definition 2.4.2, printed p. 26](https://theses.gla.ac.uk/536/) and [§5.3.6, printed p. 92](https://theses.gla.ac.uk/536/). In a single step remove $j-1$ elements and insert $j$ previously absent ones, for some $1\le j\le r$, retaining feasibility. The order takes transitive closure, whose maximal elements are exactly those with no first step. For these hereditary systems a larger feasible set with at most $r$ new elements suffices. Trim new elements until the gain is one. Here $r=n-c$ or $r=\alpha-c$. The thesis uses $k$ in two roles. Its fixed-radius conjecture and the varying co-budget question are distinct.

## 2. Common matching facts

An augmentation is a **simple** path between distinct free vertices alternating outside and inside $M$, starting and ending outside. Its cost is its number of new edges. Write $\ell(M)$ for minimum cost, infinity at a maximum matching. Symmetric difference with any larger matching contains an augmenting component. Conversely a flip is a replacement. Thus $r$-maximal means $\ell(M)>r$.

**Charging and lifting.** Comparing $M$ to any maximum matching gives at least $a=n-|M|$ vertex-disjoint augmentations, so
$$
a\,\ell(M)\le n\quad(a>0).
$$
For a local optimum $a(n-c+1)\le n$. If $n\ge 2c-1$, this forces $a\le1$. The bound is sharp at $n=2c-2$ for $c\ge3$. Take two disjoint paths on $2(c-1)$ vertices each, and leave just the ends of each path free by matching the interior consecutively. Each component costs $c-1$ to augment.

Even when $n$ is smaller, a strict drop below $n$ is equivalent to a witness of size $n-1$. Indeed, after two successive shortest flips $M,M',M''$, their first and last matchings differ by at least two augmenting components. Hence
$$
2\ell(M)\le |M''\setminus M|\le \ell(M)+\ell(M').
$$
If the first flip already reaches maximum the conclusion is immediate. Repeat to size $n-1$. Define $R$ as the maximum cost at this size when $n>0$. Thus the strict-drop test is exactly $R>n-c$. In the forced regime $\beta_{n-c}=n-\mathbf1[R>n-c]$. For smaller $n$, a strict drop alone need not decide all $b$.

**Overlap identity.** For any $M$ of size $s<n$,
$$
\ell(M)=s+1-\max_{|F|=s+1}|F\cap M|.
$$
Flipping a shortest path attains the right overlap. Conversely a gain of one includes an augmentation costing at most $|F\setminus M|$. The desired cardinality is enforced by adding $N-2(s+1)$ mutually nonadjacent dummy vertices complete to the original vertices and solving a weighted PM problem. Each resulting PM uses exactly $s+1$ original edges and every such matching extends. This gives polynomial verification in general graphs without any assumption about alternating walks. It also minimizes a cost at any prescribed size with that size substituted for $s+1$.

In particular at $s=n-1$ the test becomes
$$
\mu(M):=\max_{F\text{ maximum}}|M\cap F|\le h,\qquad h=c-1. \tag{1}
$$
Call an edge **allowed** if some maximum matching contains it and **forced** if all do. Test allowance by deleting its two ends and checking matching number $n-1$, and forcedness by deleting just the edge. A vertex exposed in any one maximum matching has only allowed incident edges. Its neighbor is matched, and we may swap the neighbor's partner.

**Small matching number, all graphs.** When $n<2c-1$, take the endpoints of a maximum matching as a cover of size $2n$. Outside it retain at most $n+2$ vertices per equal neighborhood in the cover. The outside is independent. Any matching uses at most $n$ outside vertices, so by permuting twins we may place it in the retained graph. An augmenting path in the original uses only matched vertices and two free ends. Missing free endpoints can be replaced simultaneously by unused retained twins, even from the same class. The converse follows by inclusion. This preserves every candidate size and cost, including maximum size. Enumerate matchings on at most $2n+(n+2)2^{2n}$ vertices. This is FPT in $c$ and handles isolates and empty shores.

## 3. Bipartite matching

### 3.1 A linear reconstruction after guessing the exterior

Use shores $L,R_0$. From a size-$n-1$ witness take a shortest path
$$
u_1-v_1=u_2-v_2=\cdots=u_t-v_t,\qquad u_i\in L,\ v_i\in R_0,
$$
where equals signs mark matched edges. Exactly $q=n-t\le c-1$ matching edges $E_0$ lie off the path. In the graph induced by the path there is no $u_iv_j$ with $i<j$. Such an edge would bypass $j-i$ new edges along a simple augmentation. Row $u_1$ has degree one, and every later row has both its diagonal and predecessor. Peeling the sole degree-one row together with its neighbor leaves the same property on the suffix. A single pair peels normally. An empty suffix terminates.

In a graph with a PM this is precisely the graph remaining after deleting the ends of $E_0$. With arbitrary deficiency, all additional vertices in the remainder are free. For $t\ge2$ no two free vertices are adjacent. An extra free left vertex can see only $v_1$, since starting at $v_j$ for $j>1$ gives a cheaper suffix. An extra free right vertex can see only $u_t$ by the prefix argument. Consequently delete isolates and retain one representative per **initial** group of leaves sharing a neighbor, on both shores. This only changes the identity of a free end. No row or column internal to the path was a leaf. For $t=1$ the residual matching number is one, since $E_0$ is disjoint from it and has size $n-1$. A bipartite graph with matching number one is a star plus isolates, and the same rule leaves one edge. Do not merge newly created leaves during the peel.

**Decision procedure.** Try all disjoint sets $E_0$ of at most $c-1$ edges. Apply the preceding deletions, reject an empty or unbalanced remainder, peel, and check **each predecessor edge** $u_{i+1}v_i$. Reconstruct
$$
M=E_0\cup\{u_{i+1}v_i:1\le i<t\}.
$$
Require size $n-1$. Run alternating breadth-first search from **all** free rows in the **original** graph, charging one per forward step and zero for a matched return. Accept exactly when $\ell_G(M)>n-c$. This last check guarantees soundness. The shortest-path argument guarantees completeness. No connectedness assumption is used.

For $c=1$, even without knowing $n$, trimming initial leaves and isolates preserves matching number, since one edge at most uses each group. A successful peel certifies a PM of the trimmed graph, so its length supplies $n$. The final test works with this value. Failure gives no strict drop. On failure a size comparison with $b$ may still need a maximum matching computation.

**Cost.** With adjacency lists, degrees, a live-neighbor scan at each removed row, and a set or queue of degree-one rows, each trial takes $O(N+m)$. Each edge is scanned constantly often. There are at most $\sum_{j=0}^{c-1}\binom mj=O(m^{c-1})$ trials for $m\ge1$, using $\sum 1/j!\le e$. Disjointness and subset generation fit this bound with the per-trial linear work. Thus $O(n+m)$ at $c=1$ and $O(m^{c-1}(n+m))$ on the balanced PM promise. This latter bound even covers computing the full minimum for small $n$ under that promise. Branch over each row's choice of a neighbor or no mate, pruning repeated columns. The number of leaves before pruning is at most
$$
\prod_{u\in L}(1+\deg u)\le(1+m/n)^n
\le (1+1/n)^n m^{n/2}\le e\,m^{c-1}.
$$
For the middle inequality, $(1+x)/\sqrt{x}$ increases on $[1,n]$, with $x=m/n$. Enumerate complete choices and verify each in linear time. On arbitrary bipartite graphs the trial bound uses $N$ and excludes initially computing $n$ if needed. Section 3.2 removes the parameter from the polynomial exponent.

**Small warnings.** On $C_8$ delete one edge's endpoints, leaving a six-vertex path. Its interior matching costs three to augment there. Restoring the deleted edge as matched gives an augmentation of cost two around the other side, and $C_8$ is a NO instance at $c=2$. This is order-minimal under the PM promise for a shortcut through one outside matched edge, which needs at least two new edges and a residual cost of at least three. Two disjoint edges show why unique PM alone does not give a spanning chain. The path on four vertices shows why minimizing cost at maximum size and then trimming can fail. Its middle edge belongs to no maximum matching.

### 3.2 A bound on the flexible part, with unbounded deficiency

**Lemma.** If $|M|=n-1$ and $\ell(M)=t$, then at least $n-3(n-t)-2$ edges are forced.

**Proof.** Direct nonmatching edges from rows to columns and matched edges from columns to rows. Let $d$ be minimum number of forward steps from any free row, infinity if unreachable. Give a row level $\min(t-1,d)$ and a column level $\min(t-1,d-1)$, with infinity clipped to $t-1$. Each graph edge has row level at least column level. Indeed this follows from the forward distance inequality on nonmatching edges. On matched edges both endpoints have the same raw distance, since the matched return is the only way into its row. Thus a matched edge either goes up one level from column to row or is flat at the last level.

Free rows have level zero and free columns level $t-1$. All prefixes of the shortest path realize their distances, since a cheaper directed walk to the end would shorten to a directed path. Thus the diagonal pairs $u_iv_i$ occupy levels $i-1$. At each cut between levels $j$ and $j+1$, $0\le j<t-1$, exactly one path matching edge crosses. Write $s_j$ for the number of other matching edges crossing. Let $C_j,L_j$ be the sets of columns and rows of level at most $j$, and $p=|L|-n$. Counting matched endpoints gives
$$
|C_j|-|L_j|=1+s_j-(p+1)=s_j-p.
$$
For **every** maximum matching $F$, the same count gives
$$
\#\text{crossings of }F+
\#\text{free columns of }F\text{ in }C_j+
\#\text{free rows of }F\text{ outside }L_j=s_j. \tag{2}
$$
All crossings go from a high row to a low column. In particular a cut with $s_j=0$ is closed to every maximum matching.

Mark the two extreme levels and both endpoint levels of every off-path matching edge. There are at most $2+2q$ marked levels. Every unmarked level contains exactly its two path vertices, since all free vertices and off-path endpoints are marked. Its two adjacent cuts have $s_j=0$. Equation (2) forces both vertices to be matched and prevents either partner from leaving this level. Thus its diagonal is forced. There are at least $t-2-2q=n-3q-2$ such diagonals. This also proves the vacuous cases $t=1,2$. $\square$

**FPT algorithm.** Compute one maximum matching $F$, all allowed edges $A$, and the forced edges $D$. Equivalently $D$ consists of the edges of $F$ isolated as two-vertex components of $(V,A)$. A nonforced edge of $F$ must have an endpoint rematched in another maximum matching, since otherwise both ends could be matched to each other. Let $B=F\setminus D$ and $S=V(B)$.

1. Reject the strict-drop test if $|B|>3h+2$ by the lemma. Otherwise $|S|\le6h+4$.
2. Every edge of $A\setminus D$ meets $S$. Edges incident with vertices free in $F$ are all allowed, have their other endpoint in $S$, and no two such vertices are adjacent. Group the free vertices by their neighborhoods in $S$. For purposes of the next enumeration keep $|S|$ representatives per nonempty type. There are at most $|S|2^{|S|}$ representatives. Their permutations preserve the whole graph.
3. Enumerate matchings $J$ of $A\setminus D$ on the retained vertices and $S$. The intended value is $M\cap(A\setminus D)$. At most $|S|$ free representatives are ever needed. Compute $p_J=\max_{F'\text{ maximum}} |J\cap F'|$ by weighted matching in the full graph.
4. Delete the ends of $J$ and all edges of $A\setminus D$. Find a matching of **exactly** $n-1-|J|$ edges minimizing the number $z$ of edges from $D$, rejecting infeasible sizes. Accept if $p_J+z\le h$.

Indeed every remaining edge outside $D$ is forbidden in all maximum matchings. Forced edges are in all of them. Consequently (1) for a completion is exactly the sum in step 4. Any witness appears up to a permutation of true twins. The search has at most $2^{O(c^2)}$ branches, for instance by assigning each of $O(c)$ core vertices a partner or none among $2^{O(c)}$ possibilities. The rest is polynomial with absolute exponent. For the full minimum combine with §2. The cut argument explains why choosing arbitrary outside edges as independent clique variables cannot yield W[1]-hardness on bipartite graphs unless FPT = W[1].

The implementation deliberately uses a uniform weighted matching routine. To get the stated linear bound at one, use the peeling procedure directly. For a conventional worst-case polynomial factor in the FPT routine, even $m+1$ separate allowance tests and a cubic general weighted matcher give $2^{O(c^2)}(m+1)N^3$ for the one-below-maximum test. The bounded-cover enumeration for smaller sizes has its own larger parameter factor.

## 4. General matching, including blossoms

### 4.1 Exact answer at one

Let $H$ be the spanning subgraph of all **forbidden** edges. For $n\ge1$,
$$
R(G)=n\quad\Longleftrightarrow\quad \nu(H)=n-1.
$$
Indeed (1) at $h=0$ says exactly that no edge of $M$ belongs to any maximum matching. A matching of size $n$ in $H$ is impossible. Computing $n$, testing each edge and finding a maximum matching in $H$ takes at most $m+2$ polynomial matching computations. This covers unbounded deficiency and planar graphs. In a graph on $2n$ vertices with a PM, every PM together with such an $M$ forms one Hamiltonian alternating path. An augmenting component must already use all $n$ new edges, leaving no vertices for anything else. This rules out the suggested fixed-one NP-completeness unless P = NP.

For the smallest leafless PM example take the four-vertex path $0,1,2,3$ plus $02,13$. Its middle edge is forbidden, both outside edges of the path give a PM, and $\ell(\{12\})=2$. There is no degree-one vertex. Two vertices cannot exhibit this phenomenon.

### 4.2 Exactly what two same-parity chords can do

Use one-based pairs $a_i=v_{2i-2}$ and $b_i=v_{2i-1}$ on the path of $t$ pairs. The matching is $b_i a_{i+1}$ for $i<t$. An extra $a_i b_j$ with $j>i$ is always a shortcut. A single same-parity chord alone gives none. A PM using an $aa$ edge must balance it with a $bb$ edge.

On the path with just $a_i a_j$ and $b_k b_l$ added, $i<j$ and $k<l$, the exact saving from cost $t$ is
$$
\begin{cases}
(k-i)+(l-j),& i\le k<j\le l,\\
0,&\text{otherwise}.
\end{cases}
$$
A PM using either chord must use both. Deleting the four chord ends from the path leaves even runs precisely when their increasing order alternates $a,b,a,b$, starting on $a$. This is the displayed condition. The remaining runs have unique PMs. Equivalently go forward through $a_i$, jump to $a_j$, run backward through $b_k$, jump to $b_l$ and finish forward. The skipped matched edges are exactly the two intervals of lengths $k-i,l-j$. Equality $k=i,l=j$ gives another full-length path. This proves the formula by §2 and proves a sufficient obstruction in every supergraph.

**More edges require a global test.** On $0,\ldots,7$ add $02,14,37$ to the path, with $M=\{12,34,56\}$. There is no forward jump, and the sole same-parity pair fails the shortcut condition. Yet $0,2,1,4,3,7$ is augmenting with cost three. This example is order-minimal for failure of the pair test with no forward jump. A shorter augmentation on at most six vertices can have at most two new edges. A direct edge is a forward jump. With two new edges, either both go across parity and a forward jump is needed, or the two same-parity chords suffice. The enumeration in [audit_extra.py](audit_extra.py) also checks minimality. To decide in a larger graph with many chords use §4.1, or (1) for a specified matching.

### 4.3 The flexible part is unbounded already at two

Here is a planar family suggested by SAT search and simplified to an explicit construction. For any $t\ge3$ take the path of §4.2, two more vertices $x,y$, and add exactly
$$
\begin{array}{ll}
a_i a_{i+2}&1\le i\le t-2,\\
b_i a_{i+2}&2\le i\le t-2,\\
xy,\ xb_t,\ yb_{t-1},\ ya_{t-1}.&
\end{array}
$$
Set $M=\{b_i a_{i+1}:i<t\}\cup\{xy\}$. There are $n=t+1$ pairs in a PM. The five-cycle through $a_1,b_1,a_2,b_2,a_3$ certifies non-bipartiteness. For a plane drawing start with an auxiliary triangular strip on the $a$ vertices formed by gluing the triangle on $a_i,a_{i+1},a_{i+2}$ along its first edge to the preceding triangle, with all vertices on the outer face. Place $b_i$ inside triangle $i$ for $i\le t-2$ and join it to its required corners. Beyond the final exposed edge $a_{t-1}a_t$ put a triangle with third vertex $b_{t-1}$. Across its edge $a_{t-1}b_{t-1}$ add a triangle with third vertex $y$. Attach the path $y,x,b_t,a_t$ around the outside along the side through $b_{t-1}$. Delete the auxiliary consecutive $aa$ edges.

**Enumeration of all PMs.**

* If $xy$ is used, no $aa$ edge is possible by counting. The $b_i$ can use only $a_j$ with $j\ge i$, forcing the diagonal PM on the path.
* Otherwise $xb_t$ is used. With $ya_{t-1}$ the remaining shores have equal size. Thus there is no $aa$ edge, $b_{t-1}$ takes $a_t$ and the rest is diagonal.
* With $yb_{t-1}$ exactly one $aa$ edge is required. If it is $a_i a_{i+2}$, the earlier rows force their diagonals in increasing order. Then $b_i$ takes $a_{i+1}$, since the other possible neighbors are occupied. Each $b_j$, $i<j\le t-2$, must take $a_{j+2}$ successively. These edges exist even for $i=1$.

Every displayed choice works. Their union covers every edge, and each PM contains exactly one edge of $M$. Thus $\ell(M)=n-1$, and no size-$n-1$ matching can do better since every edge is allowed. In fact each edge of $M$ is selected by its own PM. No two can be selected together. Consequently even the number of individually allowed edges **in the witness** is unbounded at $c=2$. This defeats both the bipartite bound and an attempted enumeration of only $O(c)$ individually allowed witness edges.

### 4.4 Other approaches at higher co-budgets

**An additional tractable parameter.** Steps 2–4 of §3.2 work unchanged on *any* graph if we parameterize by $p=n-|D|$, the number of nonforced pairs in one maximum matching. Free vertices are independent even in general graphs, and the twin and overlap arguments use no coloring. Compute $S$ directly without the bipartite rejection rule in step 1. The resulting time for the strict-drop question is $2^{O(p^2)}N^{O(1)}$. For the full size threshold this gives FPT in $p+c$ using §2. The family above has $p=n$ at $c=2$, so this alone does not settle the co-budget question.

An exact finite formulation puts a Boolean variable on each edge, imposes matching constraints and size $n-1$, and forbids selecting every edge of each $c$-matching $T$ for which $\nu(G-V(T))=n-c$. This is equivalent to (1) because any $c$ common edges extend to a maximum matching and conversely. At $c=2$ these are pair conflicts plus the cardinality constraint. The cardinality constraint prevents concluding tractability from 2-SAT. For any fixed $c$ the list is polynomial, but solving it is a separate question. Alternatively one can generate a violated constraint by weighted matching. Neither approach here proves P or hardness.

Guessing the $q$ exterior edges does yield a residual forbidden-edge instance at co-budget one. However, the residual witness is not uniquely determined. On the path $0,\ldots,5$ with extra edges $13,24$, the unique PM is $01,23,45$. Both $\{12,34\}$ and $\{13,24\}$ are forbidden-edge matchings exposing $0,5$. Uniqueness of the PM follows from the leaves. Restoring exterior endpoints requires a fresh global test, as even the bipartite $C_8$ shows. The Hamiltonian path approach to hardness at one is resolved by §4.1.

The [later XP algorithm](../top_end_c3/report.md) uses a bounded-width chain and simultaneous localization. Its polynomial exponent depends on $c$. Fixed-parameter tractability in $c$ remains open here.

## 5. Independent sets on bipartite graphs

Write $\gamma_r$ for Manlove's $\beta^-_{0,r}$, and put $r=\alpha-c$. Compute $\alpha=N-\nu(G)$ by König's theorem. Always $\alpha\ge N/2$. If $\alpha<2c$, then $N<4c$ and exhaustive search is FPT. In what follows $\alpha\ge2c$, so $r\ge c$. The answer for $b\ge\alpha$ is automatic.

### 5.1 Hall tests and a short candidate list

For a maximal independent set $I$ and an orientation of the shores $(X,Y)$ write
$$
S=I\cap X,\quad I(S)=S\cup (Y\setminus N(S)),\quad
d(S)=|S|-|N(S)|.
$$
Maximality gives $I=I(S)$ and $|I|=|Y|+d(S)$. An improvement exists using at most $r$ new vertices exactly when on **one** of the shores there is a set $W\subseteq X\setminus S$, $|W|\le r$, with $|N(W)\cap I|<|W|$. Indeed one may insert $W$ and delete its neighbors in $I$. Conversely split the new vertices of any improvement by shore. Their required deletions are on opposite shores, so at least one side gains. By Hall's theorem this test is equivalent to checking saturation into $I\cap Y$ of every $\min(r,|X\setminus S|)$-subset. The saturation of a superset implies saturation of each subset.

If $I$ is locally optimal but smaller than $\alpha$, comparison with a maximum independent set gives a one-sided improvement without the radius bound. Its new side has at least $r+1$ vertices. Orient that side as $X$. Then $|S|\le |X|-r-1\le c-1$. Also any nonmaximum local optimum has size at least $r$, since otherwise any $|I|+1$ elements of a maximum set would suffice. Thus a first XP algorithm tries both shores, all small $S$, and the Hall tests. Each Hall test omits at most $c$ vertices, since each shore is independent.

We need a smaller candidate list for the parameterized upper bound. The function $d$ is supermodular by submodularity of neighborhood size. For the above $S$,
$$
d(W)\le d(S)\qquad\text{whenever }|W\setminus S|\le r. \tag{3}
$$
First, $d(S\cup W)\le d(S)$ since changing to $I(S\cup W)$ adds at most $r$ new vertices. For any $T\subseteq S$, $d(T)>d(S)$ would permit removing $S\setminus T$ and inserting just $|S\setminus T|+1\le c\le r$ newly available neighbors. Hence $d(S\cap W)\le d(S)$, and supermodularity gives (3).

Set $q=|X|-r$. Skip the orientation if $q\le0$. If $|X|\ge cq$, take $c$ disjoint blocks of size $q$. Otherwise $|X|<cq\le c^2$, so enumerate all $q$-subsets of $X$. Some block $Z$ avoids $S$, by $|S|<c$ in the first case and $|S|\le r$ in the second. For each block compute a minimum-cardinality maximizer $T$ of $d$ in $X\setminus Z$. This is a closure cut. Use profit $N$ per selected row, cost $N+1$ per selected neighboring column, and implications from a row to every neighbor. The score is $(N+1)d(T)-|T|$. A source arc for each profit, a sink arc for each cost and implication capacities greater than total profit implement the maximization.

On the good block, $S$ is a maximizer by (3), and maximizers are closed under intersection. Therefore $T\subseteq S$ and $d(T)=d(S)$. The candidate $I(T)$ has exactly the required size. An improvement adding $W$ on $X$ would have $d(T\cup W)>d(S)$ with $|(T\cup W)\setminus S|\le r$, contrary to (3). An improvement on $Y$ removes a subset of $T$, so completing its remaining rows to all available columns would contradict (3) as well. This proves preservation of **every attainable nonmaximum optimum size**. Test the listed candidates with $|T|\le c-1$ on both shores and include $\alpha$ as fallback. The list has size bounded solely by $c$. At $c=1$ the only possible candidate in either orientation is the entire opposite shore. For instance $K_{2,1}$ has a one-vertex optimum at $r=1$, whereas two disjoint edges have none below two.

### 5.2 Hardness has the complementary sign

Reduce from the complement of Clique. Let $H$ be a simple graph, $3\le k\le |V(H)|$, $c=k+\binom{k}{2}$ and $d=k+1$. The excluded Clique cases are decidable directly. Pad $H$ with isolated vertices to $v=\max\{|V(H)|,2c+d+1\}$ vertices. Define a bipartite graph as follows.

* $X$ has one label per vertex and one private vertex $p_e$ per edge of $H$. Write $a=v+|E(H)|$.
* $Y$ has a vertex $y_e$ adjacent to $p_e$ and the two endpoint labels of $e$, together with $v-d$ vertices complete to $X$.

The edge vertices match to their private vertices and the universal vertices to distinct labels. Thus $\alpha=a$ and $|Y|=a-d$. Take $b=a-d$ and $r=a-c$. A local optimum of size at most $b$ must have $|I\cap X|\le c-1$, because the larger set $X$ would otherwise improve it within radius. If this intersection is nonempty, none of the universal vertices can be used. Then $|I|\le c-1+|E(H)|<a-c=r$, impossible. With no row at all, maximality forces $I=Y$.

A violation for $Y$ consists of $W\subseteq X$ with $1\le|W|\le a-c$ and $|N(W)|<|W|$. Put $B=X\setminus W$, $z=|B|\ge c$, and let $p$ count the edges whose two labels and private vertex all lie in $B$. Every universal vertex sees $W$, so
$$
a-d-p<a-z\quad\Longleftrightarrow\quad z-p\le k.
$$
If $s$ labels are in $B$, then $s\le z-p$ and $p\le\binom{s}{2}$. Consequently
$$
k+\binom{k}{2}\le z\le k+p\le k+\binom{s}{2}\le k+\binom{k}{2}.
$$
Equality forces $s=k$ and all pairs present. Conversely a clique gives precisely such a $B$ consisting of its labels and private edge vertices. Its complement is nonempty by padding. Thus
$$
\gamma_{\alpha-c}\le b\quad\Longleftrightarrow\quad H\text{ has no }k\text{-clique}.
$$
The private vertices matter. Without charging one new vertex per rewarded edge, a larger dense subgraph could satisfy the count. This is a polynomial and parameterized reduction, proving coNP-hardness and co-W[1]-hardness. It also rules out FPT unless FPT = W[1]. For input $c$, $c=\alpha-1$ independently gives NP-hardness by ordinary bipartite independent domination. Guessing $I$ and universally excluding a short improvement gives the $\Sigma_2^P$ upper bound.

### 5.3 Membership in co-W[1]

We give a reduction of the **complement** to Clique. For each of the boundedly many eligible candidates of §5.1, one must certify a short Hall violation on one of two shores. Discard candidates above $b$ or below $r$ first. We can branch over the orientations for all candidates at parameter-only cost.

Fix one test with new vertices $P$ on one shore and old vertices $Q$ on the other. Let $F$ be a maximum matching in this incidence graph. Write $d=|P|-|F|$. If $d=0$ there is no violation. Otherwise $d\le\alpha-|I|\le c$. Indeed a maximum deficiency $d$ can be gained by inserting rows and deleting neighbors, as also seen in the following construction.

**Restrict to the deficient part.** From all unmatched rows close under going to any neighbor and then to its matched row. All reached columns are matched by maximal cardinality of $F$, since reaching a free column gives an augmenting path. Write $U$ for the reached rows. They see precisely $|U|-d$ columns. Each row outside $U$ has its own distinct matched column outside $N(U)$. Intersecting any Hall violator with $U$ therefore preserves a strict violation and never increases its size. If $|U|\le r$, use $U$ itself. Otherwise set $q=|U|-r\in[1,c]$ and $k=d-1$.

For each matched row $u\in U$, let $D_u$ be the neighbors in $U$ of its matched column, including $u$. For $B\subseteq U$ put
$$
\partial B=\{u\in B:u\text{ unmatched or }D_u\not\subseteq B\},\qquad f(B)=|\partial B|.
$$
The unmatched clause takes precedence when $D_u$ is undefined. The number of columns lost on removing $B$ is $|B|-f(B)$. Hence $U\setminus B$ is a short violator exactly when
$$
|B|\ge q,\qquad f(B)\le k. \tag{4}
$$
In particular $B=U$ cannot be a false positive. The function $f$ is submodular since it is cardinality minus a sum of indicators $[D_u\subseteq B]$ over matched rows, each supermodular.

**Generating small pieces.** For each seed $u$ start with requirement $A=\{u\}$. Compute the inclusion-largest minimizer $B$ of $f$ among supersets of $A$. It is unique by closure under union, and obtainable by a cut minimizing $(|U|+1)f(B)-|B|$. Split each $u$ into an input and an output, charge $|U|+1$ on the arc from input to output, and add infinite arcs from its output to the inputs in $D_u$, or to the sink when unmatched. Put unit arcs from the source to all inputs, forcing $A$ by infinite capacity instead. Infinite means larger than all finite capacities combined. The source-side inputs form $B$, and an input in $B$ pays exactly when in $\partial B$.

Discard minima above $k$. Record each remaining $(B,\partial B)$. For each matched $x\in\partial B$, recurse requiring $B\cup D_x$. The minimum strictly increases by largest-minimizer choice. Stop at cost $k$. This yields at most $|U|(k+1)^{k+1}$ records up to a constant factor, in FPT time.

If (4) holds choose an inclusion-maximal feasible $B^*$. For any requirement $A\subseteq B^*$ the returned minimum satisfies $B\subseteq B^*$. Indeed $f(B\cap B^*)\ge f(B)$, so submodularity gives $f(B\cup B^*)\le f(B^*)$ and maximality gives containment. If $\partial B\not\subseteq\partial B^*$, pick $x$ in the difference. It is matched with $D_x\subseteq B^*$, so the corresponding branch stays inside $B^*$. Its cost must increase and cannot exceed $k$. Thus for **each** seed in $B^*$ some record covers it with boundary inside $\partial B^*$.

It follows that (4) holds iff at most $q$ records have union size at least $q$ and boundary-union size at most $k$. For necessity choose records for $q$ distinct seeds. For sufficiency use $\partial(\bigcup B_i)\subseteq\bigcup\partial B_i$. A single large record is immediate success. All remaining records have fewer than $q$ elements.

**Clique encoding.** Guess the number of records, their sizes, their boundary positions in sorted order and the equality pattern of all positions. There are fewer than $q^2$ positions per test unless it was already decided. Retain patterns with at least $q$ distinct elements and at most $k$ distinct boundary elements. Give each record slot a color class of matching records. Join two differently colored choices exactly when all cross-slot equalities and inequalities agree with the pattern. Intra-slot equalities are checked locally. A multicolored clique realizes the pattern, and every certificate gives one. For the bounded conjunction of tests use disjoint palettes and complete joins across tests. For alternatives, pad to a common parameter-bounded target of at least two with singleton colors, then take disjoint union. Trivial branches are decided directly. Construction size and time are $g(c)N^{O(1)}$. This proves W[1] membership of the complement, completing the classification.

## 6. Interpretation and limits

The fixed-co-budget and fixed-radius directions behave differently. Even when the radius-three PM instances are hard, a near-spanning shortest augmentation on a bipartite graph forces a small set of nonforced maximum-matching pairs. No bound on the ambient number of isolated or unmatched vertices is required. At a general-graph co-budget of one the overlap test is exact and needs no order reconstruction. The family in §4.3 shows why an argument that merely counts individually available edges cannot settle the next case.

For independent sets the search for a candidate can be compressed using supermodularity. The obstacle is certifying that no short Hall violation exists. The hardness construction makes this distinction explicit by leaving exactly one possible local optimum below the size threshold. In particular an unqualified NP-completeness assertion for the full input-co-budget independent-set decision would imply NP = coNP. This does not affect the NP-complete fixed-radius-one slice.

## 7. Reproduction and scope of the checks

Run from this directory with Python 3.12 and [the pinned packages](requirements.txt). The recorded runs used CPython 3.12.13, NetworkX 3.7 and python-sat 1.9.dev27, with the existing dependency directory on the import path read-only. No sibling source, build or audit is required. In a configured environment run the following, with assertions enabled.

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

Use UTF-8 redirection, for example PowerShell 7. The two probe logs are inputs to the last check. Discovery can produce different example graphs under another solver version. The formal family in §4.3 does not depend on a particular search trace.

### Enumeration

[algorithms.py](algorithms.py) implements the decision procedures. [verify.py](verify.py) independently enumerates matchings by including or skipping edges, then runs depth-first search from every free vertex with a visited bit mask, returning along the forced matched edge after each nonterminal new edge. It enumerates independent sets and compares each with **all** feasible sets of size one larger. This is a different oracle from the cut-based candidate generator. All admissible co-budgets are tested, including small matching numbers. Computing the optimum tests every threshold by monotonicity.

| Saved run | Scope |
|---|---|
| [general.log](general.log) | All labeled simple graphs on 0 through 6 vertices |
| [verify.log](verify.log) | All 1,253 unlabeled graphs through order 7, 810 seeded graphs, five additional deficiency-100 twin families and 1,596 isolated chord-pair cases |
| [bip.log](bip.log) | All labeled bipartite matrices of dimensions $1\times5,2\times5,3\times4,3\times5,4\times4$ |
| [audit_extra.log](audit_extra.log) | Heavy matching checks on all 507 ordered-shore isomorphism representatives for $3\times5$ and $4\times4$ combined, 284 general nonforced-pair thresholds through order six, minimal multi-chord obstruction and capped-twin controls |
| [separators.log](separators.log) | 22,584 one-sided Hall comparisons across 5,384 graphs, covering every $3\times3,4\times2,4\times3$ matrix and 520 seeded cases |
| [examples.log](examples.log) | Explicit planar family through $t=24$ at selected values, small two-solver controls, four- and eight-vertex counterexamples and high-deficiency tests |

The first three runs together contain **139,387 graph visits**, **4,723,629 matching visits**, 1,562,796 reconstructions from shortest-path exteriors and 396,008 independent-set threshold checks. Counts include overlaps across suites. Large seeded graphs above order 12 skip independent-set enumeration. The two largest labeled matrix suites run the peeling, distance and independent-set tests on every matrix, with the heavier FPT and small-number checks by symmetry in [audit_extra.py](audit_extra.py). Weighted exact-size comparisons are sampled in the main suites. The extra run checks all required small-number branches on its representatives. [separators.py](separators.py) generates the cut records and checks their bounded unions directly against Hall. The conversion of equality patterns to Clique is proved in §5.3. The code tests the union characterization directly.

### SAT and controls

[sat.py](sat.py) uses both CaDiCaL 1.9.5 and Glucose 4. In the matching encoding each vertex selects exactly one incident edge or its free flag. An at-most-$b$ bound imposes the size constraint. For every simple odd path of length at most $2r-1$, forbid the conjunction of its two free flags and its even-numbered edges. Matching constraints already force the other edges absent. Reversal duplicates are suppressed. There is **no prescribed matching, free pair or bipartition**. The CNF is exact for general graphs. Every returned matching in the direct comparison suite is checked against the simple-path oracle.

The independent-set master selects any independent set of size at most $b$, with valid domination and larger-shore cuts. When a shore has size above $b$, it must differ by more than $r$ additions. A second SAT instance asks for any larger independent set with at most $r$ additions. Given a violation with added set $S$, either a future candidate uses a vertex of $S$ or it must contain at least $|S|$ neighbors of $S$. Otherwise $S$ itself improves it. These valid cuts eliminate the current candidate, so the finite search is complete. Both SAT engines run both roles.

* [sat.log](sat.log) records, **per engine**, 1,315 matching graphs including 1,179 non-bipartite graphs, 1,261 YES and 2,574 NO threshold results, 119,080 path clauses, 826 independent-set controls, and 115 reduction instances with 72 YES and 43 NO. These include clique-free dense bipartite source graphs, cliques, empty graphs and seeded graphs at $k=3,4,5$.
* [transfers.log](transfers.log) checks both engines on all 1,024 labeled five-vertex graphs as Clique inputs at $k=3$, on size and radius transfers with and without a disjoint $K_4$, and on the graphs obtained in the discovery runs. Input-radius-one and radius-three tests check the co-budget substitutions. Existing published or sibling hardness proofs are invoked as inputs. No new fixed-$c$ matching hardness gadget is asserted.
* [probe.py](probe.py), [probe.log](probe.log) and [probe_more.log](probe_more.log) are exploratory. They deliberately fix a path and an off-path edge while **synthesizing** graphs, require PM certificates for selected matching edges and block PMs with excessive overlap by weighted optimization. The unrestricted SAT tests of the synthesized instances and of §4.3 are separate.

[check_logs.py](check_logs.py) compares the saved solver summaries, checks enumeration totals and validates local references. Use the log names in the table when redirecting fresh runs. The [saved consistency check](check_logs.log) also reads the bibliographic CSV files.

All correctness claims above rest on proofs. Finite agreement cannot establish hardness, exclude every other algorithm, or certify novelty.
