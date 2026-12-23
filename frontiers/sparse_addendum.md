# Unrestricted sparse repair at three and four

## Foreword

When a bipartite graph has a perfect matching, can a matching one edge short of perfect force every repair to add at least five edges? Even on 2-degenerate graphs this decision is NP-complete. The hard instances contain four-cycles. Excluding those cycles changes which arguments work, and sufficiently high girth gives a polynomial algorithm.

This addendum to [the frontier report](report.md) is dated 22 December 2026. The input is a finite simple balanced bipartite graph $G$ with a perfect matching (PM), $n\ge1$ vertices per shore and $m$ edges. A *near-perfect* matching has size $n-1$ and leaves one row and one column free. An augmentation is a simple alternating path between them. Its cost counts new edges, so cost $j$ means length $2j-1$.

Write $\ell(M)$ for the least augmentation cost and $R(G)$ for the largest $\ell(M)$ over near-perfect matchings. We ask whether $R(G)>k$, usually for $k=3$ or $4$. Both ends may vary. In a prescribed-pair test the input also specifies the free row and column.

**Example.** The six-vertex path has a unique PM. Match the second vertex to the third and the fourth to the fifth. Repairing this matching requires all three PM edges, so its cost is three. No repair needs more than three new edges on this path. The [component formula](#21-exact-transfer-through-the-strong-components) will recover this value by adding three costs of one.

## 1. Classification obtained

**Classification at four.** Deciding $R>4$ is NP-complete on connected 2-degenerate bipartite PM graphs of arboricity two that exclude $K_{3,3}$ as a subgraph. The reduction distinguishes $R=4$ from $R=5$ and has girth four. The simultaneous restriction to girth at least six remains open here.

### Proof overview

**Decompose the cost.** Contract the pairs of one PM and direct edges from rows to columns. Across strongly connected components (SCCs) a repair must retrace the matching's crossings. This makes the cost additive. At three, [a minimum cut](#22-a-matching-cut-algorithm-at-three) gives an XP algorithm in its value. A separate [residual 2-SAT test](#23-a-different-parameter-at-three-using-2-sat) is FPT in the total cycle rank of the components with rank at least two.

**Force the ends.** The [hardness proof](#3-hardness-at-four-with-degeneracy-two) uses a formula to choose the mates of two neighborhoods. Private paths keep all unintended pairs cheap. A pendant path then raises the intended cost by one. The [counterexamples](#36-adversarial-checks-and-the-failure-at-three) explain why deleting that path fails at three.

**Use the cycle restrictions.** Without four-cycles, dense neighborhoods force an upper bound of four. Random choices followed by a Hall argument attain it in [projective planes of order at least 9,999](#43-projective-planes-and-an-attempted-sparse-substitute). At [girth at least $4k$](#5-a-high-girth-polynomial-regime), two different short paths cannot join the same ends. One can therefore test a repair by forbidding a single matched edge at a time.

The [verification record](#6-reproduction-adversarial-checks-and-limits) separates finite tests from the proofs and describes the scope of the [Frontiers formalization](../lean/README_FRONTIERS.md).

### Results by graph class

| Restriction on the input | $R>3$ | $R>4$ |
|---|---|---|
| $C_4$-free | OPEN | OPEN |
| 2-degenerate | OPEN | **NP-complete** |
| $K_{3,3}$-free as a subgraph | OPEN | **NP-complete** |
| Arboricity at most two | OPEN | **NP-complete** |
| $d$-degenerate, fixed $d\ge2$ | OPEN | **NP-complete** |
| Both $C_4$-free and 2-degenerate | OPEN | OPEN |
| Girth at least 12 | **P** | OPEN here |
| Girth at least 16 | **P** | **P** |
| $C_4$-free, minimum degree $d\ge10^4$, $n\le d(d+1)$ | Always YES | Always NO |
| Planar, including forests | P, report §4 | P, report §4 |

An OPEN entry records a case unresolved by this investigation. Sections 2.2 and 2.3 also give polynomial regimes defined by cut size and residual matching choices. The two density conclusions have different, more general hypotheses in §4 below.

The $K_{3,3}$ and arboricity conditions are distinct. For instance $K_{3,3}$ itself has arboricity two. The minor exclusion is different again. For prescribed exposed ends, the simultaneous sparse hardness at both budgets in report §5 still applies.

**Rectangle test.** We use forward steps along any graph edge and backward steps on matched edges. A directed walk from a free row to a free column is enough, since a shortest such walk is simple and would have to reverse any matched forward step immediately. Only forward steps are charged.

For free $x,y$ with $xy$ absent write $T=M^{-1}(N(x))$ and $U=M(N(y))$. Cost above three is equivalent to no edge in $T\times U$, including matched edges. Indeed, an edge in this rectangle supplies a walk of cost three, or two if it is matched. Every cost-two or cost-three path uses such an edge.

## 2. What one-way structure can do

### 2.1 Exact transfer through the strong components

**Proposition 1 (component transfer).** Let $G$ be a finite balanced bipartite graph with a PM $P=\{l_ir_i\}$. Put $i\to j$ when $l_ir_j$ is an edge. For each strong component $C$ take the induced graph on both copies of its indices. For $i,j\in C$ let $w_C(i,j)$ be the largest shortest augmentation cost in new edges among matchings exposing exactly $l_i,r_j$ there. Every such entry exists.

For any prescribed free column and row in $G$, their maximum cost over matchings exposing just those vertices is the maximum of the following path values. If there is no path, the pair is infeasible.

1. Take a directed path in the condensation from the column's component to the row's component, allowing one component. Choose one graph edge per crossing.
2. Assign each component an incoming column and an outgoing row. Use the global ends at the start and finish. Each crossing supplies its source row and its destination column.
3. Sum the entries $w_C(i,j)$ for these assigned pairs.

**Proof.** Internal feasibility follows by rotating $P$ on a simple directed path from $j$ to $i$, or deleting a single pair for $i=j$.

Compare an arbitrary near-perfect matching to $P$. The symmetric difference has one alternating path from the free column to the free row, together with cycles. Contract the $P$-edges. Cycles stay within strong components, and the path visits components in condensation order without returns. Consequently the only matched edges between components are its chosen crossings. Deleting them leaves exactly the indicated defects on visited components and perfect matchings elsewhere.

**Force the return route.** Give the components distinct ranks in a topological ordering. A simple augmenting path from the final row to the initial column must traverse every chosen crossing backward. Indeed at any rank cut strictly between the initial and final ranks, exactly one matched edge crosses the cut. This is the only possible downward step, and simplicity forbids using it twice. No upward step across that cut is possible. Outside this range there is no downward crossing, so leaving the range is also impossible.

**Attain the sum.** Thus the path decomposes into internal augmentations joined by cost-zero backward steps. Conversely those internal paths concatenate with no repeated vertices. Costs add exactly. Independent optimal internal matchings glued by the selected crossings and $P$ elsewhere attain the sum.

On the six-vertex path in the Foreword the three PM pairs form singleton components in a chain. Each internal defect costs one, and the two backward crossings cost zero. The total is three.

**Dynamic program.** Store at each incoming column the greatest cost accumulated before entering its component. All continuations depend only on that column, so smaller values can be discarded. For a specified initial column give it value zero and mark all other starts unreachable. In topological order, maximize arrival value plus internal cost at each possible outgoing row, then propagate that maximum unchanged through each outgoing crossing.

Initializing every column at zero computes the unrestricted maximum in $O(m+\sum_C \lvert C\rvert^2)$ time after the internal tables, where $\lvert C\rvert$ counts PM indices. One specified initial column costs the same. Running once per initial column gives all pairs.

**Tests at three and four.** If any component alone has $R>3$, the single-component path gives a witness. Otherwise its internal entries are at most three and can all be computed using the simple prescribed-pair tests at thresholds one and two. These test a PM after deleting the ends and, for two, also the edges between their neighborhoods, with adjacent ends rejected. Hence the only budget-three oracle needed is **unrestricted** on a single strong component.

At budget four a component on a multi-component path can instead require a *prescribed* cost-three test. This explains why attaching one component can help a hardness proof at four. A one-way gadget entirely outside the path cannot affect the repair, and inside any one component every row-column pair is feasible. These facts limit attempts to rule out internal free pairs by orienting connections.

### 2.2 A matching cut algorithm at three

**Proposition 2 (matching cut).** Let $G$ be a balanced bipartite PM graph with $n$ vertices per shore and $m$ edges. Let $x,y$ be a nonadjacent row and column for which $H=G-\{x,y\}$ has a PM. Write $L',R'$ for the shores of $H$, $A=N_G(x)$ and $B=N_G(y)$. Minimize $\lvert J\rvert-\lvert I\rvert$ over sets satisfying

$$
\begin{aligned}
I&\subseteq L'\setminus B,\qquad A\subseteq J\subseteq R',\\
N_H(I)&\subseteq J.
\end{aligned}
$$

One minimum cut computes the minimum $g=g(x,y)$. Let $c$ count edges from $L'\setminus I$ to $J$ at a minimizing cut and let $T$ be the time for a bipartite PM test. Deciding whether a matching exposing exactly $x,y$ needs more than three new edges to augment takes time

$$
O\left(T+n(m+n)+\binom{c}{g}(n^2+m+T)\right).
$$

Thus the test is polynomial for each fixed $g$. The unrestricted algorithm is XP in the maximum $g$ over eligible pairs.

**Proof.** First discard adjacent pairs and pairs whose deletion has no PM. Find a PM of $H$. Use arcs of capacity $n+1$ from a source to $A$, from $B$ to the sink and on every edge of $H$ from row to column. Add capacity-one reverse arcs on this PM.

The source side of a minimum cut gives admissible $I,J$. Indeed taking $I=\varnothing$ and $J=R'$ costs $n-1$, so no minimum cut crosses a prohibitive arc. Conversely every admissible choice avoids such arcs. No row in $I$ is matched outside $J$. Hence exactly $\lvert J\rvert-\lvert I\rvert$ PM edges enter $J$ from outside $I$, for **every** PM. Unit path augmentation takes at most $n-1$ iterations.

**Guess the crossing edges.** Enumerate all $g$-edge matchings $F$ in $(L'\setminus I)\times J$ of $H$, rejecting repetitions of endpoints. Delete their endpoints and forbid all remaining crossings. Set

$$
\begin{aligned}
T_0&=\{u\mid uv\in F,\ v\in A\},\\
U_0&=\{v\mid uv\in F,\ u\in B\}.
\end{aligned}
$$

**Test the remaining choices.** Test the rectangle in the original graph on $T_0,U_0$. If nonempty reject this branch. When a residual matching edge would assign a mate to a column of $A$, forbid that edge if its row sees $U_0$. When it would assign a mate to a row of $B$, forbid it if its column sees $T_0$. Test for a residual PM.

All other row mates of $A$ lie in $I$ and all other column mates of $B$ lie outside $J$. There is no edge between them. These are therefore exactly the restrictions needed for the rectangle criterion. Precomputing the two forbidden neighborhoods gives the stated bound.

The same reasoning gives another useful bound. If either end has degree at most a fixed $d$, enumerate just its distinct mates in at most $n^d$ ways, check fixed conflicts and apply the same opposite-side edge deletions. Thus at three any remaining hard pair must have two large neighborhoods. Bounded degeneracy alone gives no such endpoint bound.

**Counterexample to a constant cut bound.** Take $t\ge2$ internally disjoint five-edge paths $x-a_i-u_i-v_i-b_i-y$ and no further edges. The graph is planar by drawing the paths as disjoint arcs between the two ends, has girth ten, is 2-degenerate by removing path interiors first, and has a PM by taking one entire alternating path matching and matching the other interiors internally.

For the specified pair $x,y$ the cut value is $t$. Every arm carries its own unit of flow along $a_i,u_i,v_i,b_i$ in the cut network, and the source-side columns $A$ alone attain $t$. Even deleting direct edges $B\times A$ cannot help since none exist.

Nevertheless $R=3$. The matching of all interiors exposes $x,y$ at distance five. In any near-perfect matching, select the arms using a matched edge at either hub. There are at most two. Any arm with one such edge has an odd number of remaining interior vertices and requires at least one free vertex. Any arm with no such edge and an interior hole requires at least two free vertices. If a hub is free it already accounts for one hole.

Consequently two arms suffice to contain the matched hub edges and both holes, adding an arbitrary other arm if needed. They induce a ten-cycle with a near-perfect matching. Its two arcs between the holes are alternating, and the shorter has at most five edges. This proves the upper bound.

### 2.3 A different parameter at three, using 2-SAT

A large cut can leave only a few local choices. Fix a nonadjacent pair $x,y$. Delete the two ends and all edges $B\times A$ in the notation of §2.2. These edges would give a two-step repair if matched. Reject the pair if no PM remains.

Contract any remaining PM and form the strong components as in §2.1, now in this **residual** graph. Every residual PM is an independent choice of one PM per component, since the symmetric difference with the fixed PM consists of cycles. Cross-component edges are never used as matching edges. Keep the entire original graph for testing conflicts, including these edges.

**Proposition 2a (residual choices).** Let $G$ be a balanced bipartite PM graph with $n$ vertices per shore and $m$ edges. Let $x,y$ be a nonadjacent row and column. Suppose deleting $x,y$ and all edges from $N(y)$ to $N(x)$ leaves a PM. Contract its pairs, directing row-column edges forward. For each strong component $C$ let $r_C$ be the number of edges minus the number of vertices plus one in its uncontracted induced residual graph. Put

$$
\rho(x,y)=\sum_{C:\,r_C\ge2} r_C.
$$

With $T$ the cost of a PM test, deciding whether a matching exposing exactly $x,y$ resists all augmentations of cost at most three takes $O(2^{\rho(x,y)}(n^2+m+T))$ time. The unrestricted decision is FPT in the maximum of this parameter over feasible residual tests. It is polynomial when each component has at most two PMs, even with exponentially many global PMs.

**Proof. Classify the choices.** Every internal edge belongs to a PM because every nonloop arc is on a directed cycle, and flipping the associated alternating cycle uses that edge. With at most two PMs the union is either one edge or an alternating cycle, by connectivity and the degree bound two in the union.

Conversely a connected graph of cycle rank $r$ has at most $2^r$ PMs. To enumerate them choose any subset of the $r$ non-tree edges as the non-tree part of the matching, reject repeated endpoints, delete their endpoints, and use only the spanning tree edges in the remainder. The forest has at most one PM, found by repeatedly matching a leaf or rejecting an isolated vertex. This proves the equivalence of binary choices and $r_C\le1$.

**Encode the conflicts.** Enumerate one PM on each component of rank at least two. For each simultaneous choice give every two-option component a Boolean variable and keep singleton choices fixed. For each row or column, membership in the corresponding mate set $T$ or $U$ of §1 is now a constant or a literal, since it is determined by that vertex's component alone. For every original edge $uv$ impose $(u\notin T)\lor(v\notin U)$. These are exactly the rectangle constraints, including within-component and constant cases. Solve 2-SAT by its implication graph.

**Count the branches.** Enumerating all non-tree bits of the larger components at once costs at most $2^\rho$ branches. Binary component tables can be built once in linear total time. This proves the bound. It gives a polynomial test on the five-edge bundles, where every eligible residual PM component for the hub pair is a singleton edge.

There is no bound here on $\rho$ for the full sparse classes.

## 3. Hardness at four with degeneracy two

**Theorem 3 (unrestricted cost four).** Let $G$ be a connected balanced bipartite graph of degeneracy two with a perfect matching. It is NP-complete to decide whether a matching one edge short of perfect needs more than four new edges to augment. The reduction has arboricity two, excludes $K_{3,3}$ as a subgraph, has girth four and distinguishes maximum costs $R=4$ and $R=5$. Every cost-five near-perfect matching exposes the same designated ends.

**Proof plan.** First bound the number of occurrences of each sign so that deleting the truth rows will certify degeneracy two. In the base graph, read an assignment from a matching with the intended free ends. Then bound the costs for all free pairs before attaching a two-edge path.

### 3.1 Formula and graph

Reduce from 3-SAT. Remove tautological clauses, repeated literals and unused variables, handling trivial instances separately. Use nonempty formulas with $v\ge1$ variables, $c\ge1$ clauses of lengths one through three, and $l$ occurrences.

To obtain the required occurrence bounds, replace the $t$ occurrences of each variable by different clones, retaining signs. For $t\ge2$ add the $t$ binary clauses $\neg X_i\lor X_{i+1}$ cyclically on those clones. They enforce equality since one true value forces all, and both constant assignments work. For $t=1$ add nothing.

After cloning, each variable appears at most three times, with at most two occurrences of either sign and at least one sign occurring at most once. Each clause still contains distinct variables. Use $v,c,l$ for the resulting counts.

**Build the base.** Use disjoint vertices for all the following roles.

* Make truth rows $t_i^0,t_i^1$, clause rows $b_j$ and literal columns $l_{jr}$, one per occurrence. Put the truth rows in $W$. Initially the literal columns form $Z'$. If $l>c+v$, add $l-c-v$ filler rows to $W$. If $l<c+v$, add $c+v-l$ filler columns to $Z'$. Thus $\lvert W\rvert+c=\lvert Z'\rvert+v$.
* Put $D=W\cup\{b_j\}$ and $Z=Z'\cup\{z_1,\ldots,z_v,z,H\}$. The new columns are all distinct. In particular $\lvert Z\rvert=\lvert D\rvert+2$.
* Add rows $x,G_0,B,p$, columns $q,y$, and one row $s_i$ and column $a_i$ per variable. Put edges $xq,G_0q,Bq,py,pH$, and every edge from $B$ to $Z$.
* Column $a_i$ sees precisely $x,s_i,t_i^0,t_i^1$. Add $s_iH,s_i z_i$. Row $b_j$ sees $y$ and all its literal columns. Each literal column also sees the truth row making its occurrence false.

**Private paths.** For every $(u,w)\in D\times Z$, including pairs with a direct edge, make **two** disjoint copies of a new column $\alpha$ and row $\gamma$. Put

$$
u\alpha,\quad G_0\alpha,\quad \gamma\alpha,\quad \gamma w.
$$

Private names are never reused. There are no other base edges.

**Add the tip.** For the final graph add just the path $x-q_*-x_*$, with a new column and row. Its role is to shift a prescribed cost-four witness to cost five. The control of all other pairs comes from the new base graph.

The base is balanced, since $\lvert D\rvert+4+v=\lvert Z\rvert+2+v$. The final side size is $\lvert D\rvert+v+5+2\lvert D\rvert\lvert Z\rvert$. All edges are explicit and constructing the graph takes quadratic time in formula length.

Every member of $D$ is connected to every member of $Z$ by a path. All other vertices are attached to this connected part by the listed edges, including the private pairs and the final pendant path.

### 3.2 Graph class

**Eliminate the private vertices.** Remove the pendant path from its tip, then every $\gamma$ of degree two, then every $\alpha$ with remaining neighbors $u,G_0$. Remove $G_0$, then $q$, and remove $p$. Remove all $z_i$ (neighbors $B,s_i$), $z$ and any filler columns or isolated filler rows. Now $s_i$ has at most $H,a_i$ left, so remove all $s_i$, then $H$. Keep $x$ until after removing the variable ports.

**Eliminate the variable ports.** At each variable the truth row of the less frequent sign of conflict has at most one literal edge and its $a_i$ edge. Remove this truth row. Column $a_i$ now has at most $x$ and the other truth row. Remove it, then the second truth row which has at most two conflicts. After the ports are gone, remove $x$. Each literal column now has at most $B,b_j$, and after removing these columns all remaining vertices form a forest. This is a degree-two removal order.

**Check sharpness.** A four-cycle $u-\alpha_1-G_0-\alpha_2-u$ witnesses girth four and degeneracy at least two. The two-forest argument from report §5.1 gives arboricity at most two, and the cycle excludes arboricity one. A subgraph $K_{3,3}$ would have minimum degree three.

### 3.3 The prescribed test

**Extract an assignment.** Let $x,y$ be exposed in the base. Then $pH$ is matched. If $q$ were matched to $B$, the edge $BH$ would give an augmentation costing three. Thus a matching surviving three rounds has $G_0q$. For the same reason $s_i$ cannot be matched to $a_i$, since $s_iH$ exists. Each $a_i$ therefore chooses a truth row.

No $b_j$ can be matched to any $\alpha$, since $G_0$ sees every $\alpha$. Hence each $b_j$ chooses one of its own literals. No chosen truth row can falsify a chosen literal by the rectangle criterion. These choices give a satisfying assignment.

**Build a matching.** Conversely choose any assignment and any one literal per clause. Match the chosen truth rows to $a_i$, the $b_j$ to their chosen literals, and use $G_0q,Bz,pH,s_i z_i$. The remaining rows in $D$ and columns in $Z$ have equal number by balance. Pair them by any bijection, using the outer edges $u\alpha,\gamma w$ of one private copy per pair. Use middle edges on every other copy.

This exposes just $x,y$. There are no matched edges from $N(y)$ to $N(x)$. The rectangle has an edge exactly when a chosen literal is false. So the cost is three in that case and above three otherwise.

**Supply a PM.** In any case one unused copy ending at $H$ gives the walk through $q,G_0,\alpha,\gamma,H,p,y$ of cost four, since $H$ was already used by $p$. Augmentation proves existence of a base PM even for unsatisfiable inputs. Extend it with the last pendant edge to get a PM of the final graph.

### 3.4 Uniform repair bounds

We prove for the **base** that every near-perfect matching has cost at most four, and that an exposed $x$ with any exposed column other than $y$ has cost at most three. No choice of a matched edge is assumed. In the proof we can exclude an exposed adjacent pair, which already costs one.

**Routes.** Fix $w\in Z$ such that no private row ending at $w$ is free. From any row in $D\cup\{G_0\}$ we can reach $w$ within two forward steps. Use the two copies for that source and $w$, taking any source in $D$ when starting at $G_0$. In each copy the row $\gamma$ is matched either to its private column or to $w$. At most one $\gamma$ can be matched to $w$, so a middle matched edge gives the desired route.

If the free row is not a private $\gamma$, every route just described exists. If the free row is a private $\gamma_0$ with endpoint $w_0$, it reaches its own $\alpha_0$ and hence a row in $D\cup\{G_0\}$ at cost one, because $\alpha_0$ cannot be free. From that row every route to $w\ne w_0$ exists, and the original free row sees $w_0$ directly. Thus from the free row in this case **every** $w\in Z$ is reached within three steps. This covers the one source whose own copy may be broken.

**All target columns other than $y$.** A free member of $Z$ needs no extra step once reached. Each other possible target apart from $y$ can be entered from some $w\in Z$ at one additional forward step.

* If $\alpha$ is free, its $\gamma$ is matched to the corresponding $w$, or the adjacent free pair already succeeds.
* If $q$ is free then $B$ is matched in $Z$, unless $B$ is the free adjacent row.
* If $a_i$ is free then $s_i$ is matched to $H$ or $z_i$, unless again adjacent and free.

**The start at $x$.** A free $a_i$ or $q$ immediately succeeds. Otherwise $q$ is matched to $B$ or $G_0$. In the first case $x$ reaches all $Z$ within two steps, and a free $\alpha$ by step three. In the second case $x$ reaches every $\alpha$ within two steps and all $Z$ by three, using the intact-copy argument.

If $y$ is free, $pH$ is matched and the last step from $p$ succeeds by four. The argument for non-$y$ columns also works from a reached $x$ matched to some $a_i$, as long as the free row is not private. It uses only the edge to $q$ unless the target is an immediate neighbor.

**Other free rows.** The remaining starting vertices fall into three cases.

* From $D$ or $G_0$ the two-step routes suffice. From $B$ all $Z$ are immediate. A free private row has the three-step guarantee above.
* From $p$, a matched $y$ leads in one step to a clause row. If $y$ is free the repair is immediate.
* From $s_i$, either $a_i$ is free or its mate is a truth row or $x$. In the truth case all $Z$ are reached by three. For a mate $x$ and non-$y$ target use the preceding paragraph at extra cost one. If $y$ is free and $p$ is matched, the edge $s_iH$ and $pH$ finish within two.

Whenever $y$ is the free column, either $p$ is free or $pH$ is matched. Reaching $H$ therefore suffices with one more step. Together these cases prove both bounds.

### 3.5 Returning to unrestricted cost four

**Project a witness.** A matching of cost above four cannot leave $q_*$ free because the pendant tip would then also be free. If $q_*$ is matched to the tip, restriction gives a near-perfect base matching with the same free ends and an available repair within four.

Otherwise $q_*$ is matched to $x$, the tip is free, and deleting the added path exposes $x$ in the base. Every simple augmentation starts with the two pendant edges and then follows a base augmentation. The exact shift is one. The uniform bounds force the other end to be $y$ and the prescribed test forces satisfiability.

**Lift a solution.** Conversely lift the successful prescribed matching by matching $xq_*$ and exposing the tip. A false formula gives $R=4$ by lifting any assignment, and a true one gives $R=5$. This completes the proof, with membership in NP by alternating search.

### 3.6 Adversarial checks and the failure at three

The [finite tests](#6-reproduction-adversarial-checks-and-limits) include searches for unintended ends. The following explicit matchings show why the pendant path and the guard edges are both needed for this construction.

**Counterexample without the tip.** Omitting the tip fails at three. For $(X)\land(\neg X)$ the solver finds cost four from $p$ to $\alpha_{38}$. In code names the nondefault matched edges are

~~~text
B q   x a0   s0 H   b0 y   t0.0 c4   r4 f0   G c12
r12 l0.0   t0.1 c18   r18 z0   r38 l1.0   b1 c45   r45 z
~~~

Add all private middle edges on still unused endpoints. Leave the designated free column unused. The clause rows can use private columns once $G_0$ is displaced.

**Counterexample without the guards.** Removing the guarding edges $G_0\alpha$ from the final construction lets the same false formula expose the tip and $\alpha_{19}$ at cost five. These two matchings refute the respective variants.

**A witness on every base.** The following construction works for every formula in §3. Choose a truth row $u$ for the first variable. Use $xa_1,s_1H,b_1y,Bq$ and $s_i a_i$ for all other variables. Expose $p$ and the private column $\alpha$ of one copy for $(u,z)$, matching its $\gamma$ to $z$. Match $G_0$ to the private column of a copy for $(u,z_1)$ and match its private row to $z_1$.

Pair all $D\setminus\{b_1\}$ to $Z\setminus\{H,z,z_1\}$ by private paths and match unused middle edges. The sizes agree and none of these paths is already used.

**Verify the cost.** The mates of $N(p)$ are $s_1,b_1$. The mates of $N(\alpha)$ are $z$ and two private columns with source $u$. Neither $s_1$ nor $b_1$ sees any of those three columns. Thus the cost is exactly four. This obstruction is independent of the earlier private-path counterexample in report §5.4.

## 4. Four-cycle-free graphs and dense routing

The two effects below go in different directions. At cost four, a large enough degree forces a quick repair for every matching. At cost three there is room to choose mutually avoiding mates, even at very high density. The completion of these choices is a separate Hall problem.

### 4.1 An upper bound at four

**Proposition 4 (dense upper bound).** In a balanced $C_4$-free bipartite graph with a PM, minimum degree $d$ and side size $1\le n\le d(d+1)$, every matching of size $n-1$ can be augmented with at most four new edges. Thus $R\le4$.

**Proof.** For a matching surviving four rounds, take the mate sets $T,U$ from §1. Each has at least $d$ vertices. Any $d$ rows see at least $d^2-\binom d2=d(d+1)/2$ columns by truncating inclusion-exclusion after the pair terms, since two rows share at most one neighbor. The dual bound holds for columns.

All of $N(T)$ and $N(U)$ must be matched, and no matched edge can join them, since otherwise the forward search from $x$ and backward search from $y$ join in cost at most four. Counting disjoint sets of matched edges gives $n-1\ge d(d+1)$, a contradiction.

### 4.2 A lower bound at three

**Theorem 5 (avoiding a three-step repair).** In any balanced $C_4$-free bipartite graph with minimum degree $d\ge10^4$ and side size $n\le 3d^2/2$, some matching of size $n-1$ admits no augmentation with at most three new edges. With a PM this gives $R>3$. If also $n\le d(d+1)$, Proposition 4 gives $R=4$.

**Proof plan.** Choose nonadjacent ends of moderate degree. Select mates for their neighbors to make the rectangle empty, while limiting the number of neighbors each remaining vertex loses. Use expansion on both shores to finish the matching.

**Choice of ends.** Choose $x$ of minimum degree, transposing the shores if necessary. Counting pairs of neighbors shows $n\ge d(d-1)+1$ and the mean degree on either shore is at most $(1+\sqrt{4n-3})/2<1.3d$. Indeed the sum of the binomial coefficients $\binom{\deg u}{2}$ over either shore is at most $\binom n2$, and convexity gives the mean bound.

Since the mean is below $1.3d$, fewer than $0.65n$ columns have degree above $2d$. At least $0.35n$ columns have degree at most $2d$, so one of these, $y$, is not adjacent to $x$. The proof below works for any nonadjacent ends each of degree at most $2d$.

**Separate the domains.** Put $A=N(x)$ and $B=N(y)$. For each $a\in A$ take a domain of $d-2$ possible row mates from $N(a)\setminus(B\cup\{x\})$. There are enough since $a$ and $y$ share at most one row. For each $b\in B$ take $d-2$ possible column mates from $N(b)\setminus(A\cup\{y\})$. Domains on each shore are pairwise disjoint, since all the defining vertices on that side already share the special end.

Between a row domain and a column domain the conflict edges form a partial matching. A row outside $B$ has at most one neighbor in the column domain of $b$, or it shares two neighbors with $b$. The dual argument gives the other degree bound.

**Choose mates.** Draw one independent uniform row per $a$ to get $T$. In any particular column domain let $Q$ count choices not adjacent to $T$. Each option survives with probability at least $(1-1/(d-2))^{2d}$, so

$$
\mathbb E Q\ \ge\ (d-2)\left(1-\frac1{d-2}\right)^{2d}\ge d/9.
$$

For the last bound use $\log(1-1/(d-2))\ge-1/(d-3)$ and $d\ge10^4$.

Changing one draw can change the count by at most one, as each draw forbids at most one option. The [bounded differences inequality](https://www.stat.cmu.edu/~arinaldo/Teaching/36710/F18/Scribed_Lectures/Sep24.pdf#page=1) gives $\Pr(Q<d/18)\le\exp(-d/324)$. Thus except with probability at most $2d\exp(-d/324)$ all domains retain at least $d/18$ choices. On success choose one of these uniformly and independently per $b$ to get $U$. This guarantees the empty rectangle.

**Control deletion losses.** Each column outside $A$ sees at most one row in each row domain. Likewise each row outside $B$ sees at most one column per column domain. With $t=\lceil d/12\rceil$ the probability a fixed such column loses at least $t$ neighbors to $T$ is at most $\binom{2d}{t}(d-2)^{-t}$.

For a fixed row and $U$, conditional on any successful first stage, the bound is $\binom{2d}{t}(18/d)^t$. Both are at most $(432\mathrm e/d)^t$ by $\binom{2d}t\le(2\mathrm e d/t)^t$. A union bound gives total failure probability at most

$$
\begin{aligned}
&2d\exp(-d/324)\\
&\quad{}+3d^2(432\mathrm e/d)^{\lceil d/12\rceil}<1/2.
\end{aligned}
$$

At $d=10^4$ the first term is below $10^{-8}$ and the second is bounded by $3\cdot10^8(0.12)^{833}$. The continuous bounds replacing the exponent by $d/12$ decrease thereafter by logarithmic differentiation.

**Complete the matching.** Remove $x,y,A,B,T,U$. The residual shores have the same size $n'$. Each residual vertex loses at most one neighbor to the opposite special neighborhood by four-cycle-freeness, none to the corresponding free end, and at most $t-1$ to the selected mates. Its degree is at least $D=d-t\ge0.9d$.

**Verify expansion.** In a four-cycle-free graph of minimum degree $D$, every nonempty set $S$ of $s$ vertices on one shore satisfies

$$
\lvert N(S)\rvert\ge\frac{sD^2}{D+s-1}.
$$

To see this, keep exactly $D$ edges from each selected vertex. The resulting neighbor degrees have sum $sD$ and sum of squares at most $sD+s(s-1)$ by counting common neighbors. Apply Cauchy–Schwarz.

**Apply Hall on both shores.** This expansion is at least $s$ for $s\le D^2-D+1$, which here covers $s\le(n'+1)/2$. It holds on both shores. Any larger violating set would leave at least $n'-s+1$ vertices on the opposite shore with all neighbors in a set of size $n'-s$. Choosing exactly $n'-s+1$ of them contradicts the small-set bound. Thus Hall gives a residual PM. Together with the chosen mates it gives the desired cost by the rectangle test.

**Finding a witness.** The threshold is conservative. The decision on this class is constant once the numerical promise is known. The proof also gives an expected polynomial-time witness algorithm by repeating the two sampling stages and checking the residual PM, with success probability at least one half per trial. The count estimates depend on density and minimum degree. They cannot be substituted for a proof on arbitrary $C_4$-free graphs.

### 4.3 Projective planes and an attempted sparse substitute

**Corollary (projective planes).** In the incidence graph of any finite projective plane of order $q\ge9999$, the maximum shortest augmentation cost of a matching one edge short of perfect is $R=4$. The bound $R\le4$ holds at every order.

**Proof.** A [projective plane of order $q$](https://doi.org/10.37236/2831) has $n=q^2+q+1$ points and equally many lines, with degree $d=q+1$ in the incidence graph. Distinct lines meet once, so the graph is four-cycle-free. Regularity gives a PM by edge counting in Hall's inequality.

Since $n=d(d-1)+1\le d(d+1)$, Proposition 4 applies. At $q\ge9999$ we also have $d\ge10^4$, so Theorem 5 supplies the reverse bound. Thus even an unattached large plane fails as a universal cost-three router. This conclusion leaves open what other attachments can achieve.

**Finite orders.** The [plane experiments](#finite-projective-planes) exclude $R>3$ at orders 2 and 3 by SAT and give $R=4$ at orders 4, 5, 7, 11, 13 and 17 for the tested planes. These tests give no classification of the remaining smaller orders.

### A failed construction with target-specific guards

One direct attempt to maintain girth six in the sparse construction used the base of report §5 with only one private path per ordinary nonedge. For every target $v$ with at least one such path, add a private column $Q_v$ adjacent to $x$ and a new row $G_v$, and connect $G_v$ to all private columns on paths ending at $v$. Attach the single two-edge path at $x$.

No row other than $G_v$ shares two of those private columns, since there is at most one per source for a fixed target. No old row shares a private column and $Q_v$ with $G_v$, and distinct guards share no columns. This preserves girth at least six.

Remove the pendant vertices, then all $Q_v$, then the private path rows and columns and the guards, and finally the old base in its previous order. This proves degeneracy at most two.

To see PM existence, make the old port choices, complete the remaining ordinary pairs as before and use every $G_v Q_v$. A selected truth row and selected literal column are either adjacent or have an unused middle edge on their path because both endpoints were used at ports. Hence the prescribed pair can be augmented and a PM exists.

**Counterexample.** The obstruction moves to the guard columns. The [exact counterexample](verify_boundaries.log) on $(X)\land(\neg X)$ has 27 vertices per side, girth six, degeneracy and arboricity two. It exposes the private row `r21` and guard column `Qv0` at cost five. In the names of [the script](verify_boundaries.py) the nondefault matched edges are

~~~text
x a0    b0 y    b1 a1    b2 a2    t0.1 l2.0    t0.0 c6
r6 z0   r9 v0   u1 c21   u2 c33   r33 l1.0    sx0 px0
Gl2.0 Ql2.0    Gz0 Qz0    Gv0 c9    Gl1.0 Ql1.0
~~~

Use the remaining available middle edges. Displacing `Gv0` onto `c9` forces `r9` onto `v0`. The free row must pay to enter the ordinary part, and the reverse search from the guard column can also require two steps. Thus replacing a shared guard by target-specific guards loses the uniform cost bound.

## 5. A high-girth polynomial regime

**Proposition 6 (high girth).** Let $k\ge1$ be an integer. In a balanced bipartite graph with a perfect matching and girth strictly greater than $4k-2$, one can decide in polynomial time whether some matching one edge short of perfect needs more than $k$ new edges to augment. Since all cycles are even, girth at least $4k$ suffices.

**Proof. Uniqueness.** For any proposed free pair there is at most one simple path of length at most $2k-1$. Two distinct such paths would contain a cycle in their union of length at most $4k-2$.

**Test a pair.** Find the shortest path by BFS. If absent or too long, test a PM after endpoint deletion. If it is a single edge, reject the pair. Otherwise the path augments exactly when all its even-position edges, numbering from one, are matched. Every odd-position edge is then forced unmatched by the free ends or an incident matched edge. Test the endpoint-deleted graph with each even-position edge separately forbidden and accept if any test succeeds.

**Cost.** Over all pairs this costs $O(n^2(n+m+kT))$ with $T$ the PM cost. At girth ten and budget three the five-edge bundle shows exactly why uniqueness can fail.

For input $k\ge n$ the PM itself bounds the cost by $n$, so one may reject before running the tests.

## 6. Reproduction, adversarial checks and limits

### Formal scope

The [Frontiers guide](../lean/README_FRONTIERS.md) covers 149 theorems across both reports. With a diagonal PM, [component transfer](../lean/Frontiers/SCCTransfer.lean#L335) and [attainability](../lean/Frontiers/SCCTransfer.lean#L444) account for every possible cost along a component path.

For a nonempty occurrence set and no empty clause, [cloning](../lean/Frontiers/Cloning.lean#L95) preserves satisfiability. The [prescribed test](../lean/Frontiers/Guard4.lean#L83) concerns the base. The [uniform bound and forced ends](../lean/Frontiers/Guard4.lean#L149) distinguish it from the graph with a tip. For clauses of size at most three the [reduction](../lean/Frontiers/Guard4.lean#L162) proves the cloned graph's degree-two elimination order, connectivity, PM and both values of $R$.

The [density bound](../lean/Frontiers/SparseBounds.lean#L101), [path uniqueness](../lean/Frontiers/SparseBounds.lean#L171) and [even-edge criterion](../lean/Frontiers/SparseBounds.lean#L296) give Proposition 4 and the combinatorial tests in Proposition 6. The sampling proof of Theorem 5, the algorithmic time bounds and the SAT runs are outside this formalization.

### Reproduction

Use the environment in report §6 with CPython 3.12.13, the [pinned libraries](requirements.txt) and assertions enabled. From this directory the following PowerShell loop runs the additional scripts.

~~~powershell
$tests = @("verify_components","verify_cut","verify_binary","verify_guard4","verify_moved_holes",
           "verify_boundaries","verify_planes","verify_router_checks","verify_plane_dual")
foreach ($test in $tests) {
    python3.12 -B -u ($test+".py") | Tee-Object -FilePath ($test+".log")
    if ($LASTEXITCODE -ne 0) { throw $test }
}
~~~

### Component, cut and reduction checks

The [component checker](verify_components.py) recomputes the table by enumeration of all near-perfect matchings and compares it with the transfer algorithm. [Results](verify_components.log) cover 4,585 graphs, all labeled matrices with the identity diagonal through side four plus 420 samples. All 61,124 feasible and 20,405 infeasible pairs agree.

[Cut experiments](verify_cut.log) compare [the algorithm](verify_cut.py) to full enumeration on 14,453 pairs, separately minimizing over all admissible inner row sets on feasible nonedges. The bundle checks use $t=2,3,6,12,24$ and both unrestricted SAT backends.

The [binary-choice checker](verify_binary.py) uses independent full PM enumeration inside each small component and checks the rank bounds directly. Its [14,453 pair comparisons](verify_binary.log) include 716 viable rank-parameter-zero tests and positive parameters through eleven. The unrestricted SAT checks on the bundles are in [the cut log](verify_cut.log).

The labels in §3 agree with [`guard4.py`](guard4.py), up to typography and zero-based indices. The code calls $G_0$ `G`.

[The main script](verify_guard4.py) and [log](verify_guard4.log) include 12 symbolic tests over three incidence patterns, 12 concrete tests before and after cloning, 436 direct lifts with checked exact costs, and the earlier designs and negative controls.

The symbolic solver chooses all literal signs and every matching edge. On NO queries it must falsify a clause for every possible truth assignment. The wrong-end query forbids just the designated pair. The largest cloned NO graph had 2,221 vertices per side and 8,853 edges. Both engines returned UNSAT for an unrestricted cost above four there.

The [direct construction](verify_moved_holes.py) checks [all 276 sign choices](verify_moved_holes.log) of the test patterns and two cloned cases. For Proposition 6 the [finite checks](verify_boundaries.log) compare 100 decisions to unrestricted SAT, including 26 YES at three and 15 YES at four.

### Finite projective planes

[Plane experiments](verify_planes.log) use [homogeneous coordinates](verify_planes.py) over prime fields and the four-element field. At orders 2 and 3 the unrestricted threshold-three SAT tests are UNSAT. At orders 4, 5, 7, 11, 13 and 17 they are SAT. By Proposition 4 all six positive cases have $R=4$.

Independently, 500 trials per order select mates for a specified nonincident pair and solve residual PM exactly. The six positive orders yielded respectively 38, 91, 300, 488, 496 and 500 complete cost-four witnesses. No assertion is made for untested intermediate orders on the basis of sampling.

At four, the [forward encoding](verify_router_checks.log) returned UNSAT on order 4 and reached the CaDiCaL conflict cap on order 5, where Glucose returned UNSAT.

A [second formulation](verify_plane_dual.py) propagates two steps backward from the freely chosen column as well. It forbids a meeting with a row forward-reachable in two steps or with the free row. Either meeting gives a repair within four, so these added implications preserve every genuine witness. With the larger conflict budget [both solvers returned UNSAT](verify_plane_dual.log) on order 5. For larger tested orders the upper bound relies on the proof in Proposition 4. The tests at three leave both ends free in all orders.

### SAT and structural checks

**SAT.** The encoding in [`common.py`](common.py) chooses matched edges and both exposed vertices with exactly-one constraints and propagates alternating reachability. Every actual walk forces the appropriate labels, while exact reachability extends any valid matching. Thus overestimating reachability cannot create a false positive or remove all encodings of a true witness.

Each satisfying model is checked by direct alternating BFS. The constructions are tested with both CaDiCaL 1.9.5 and Glucose 4. The unrestricted searches do not pin a free pair. The extra wrong-pair run disallows just the intended simultaneous pair.

Every signed input generated in the three symbolic patterns is also separately audited for graph properties in [`verify_router_checks.py`](verify_router_checks.py). The 276 sign choices use fixed clause incidence patterns. A [repeat audit](verify_router_fast.log) with the optimized triple counter gives the same counts. The unsplit cases include formulas that need cloning for the promised degeneracy. The SAT results and the class checks address different questions.

**Structure.** The script [`audit_sparse.py`](audit_sparse.py) records in order the side size, edge count, maximum degree, girth, degeneracy, arboricity, presence of a $K_{3,3}$ subgraph, PM, planarity and connectivity. It uses bipartite maximum matching, NetworkX core decomposition and planarity, and either an exhibited pair of common neighbors or a shortest-cycle computation.

The $K_{3,3}$ test counts triples of opposite neighbors. To avoid generating all triples of two giant hubs, count triples on the other vertices and add the two hub memberships directly. Any three vertices have at least one outside those hubs. Girth above four already rules out $K_{3,3}$.

The arboricity calculation uses [Nash-Williams' forest decomposition theorem](https://doi.org/10.1112/jlms/s1-39.1.12). For a proposed bound $a$, every nonempty set $S$ must satisfy $e(S)\le a(\lvert S\rvert-1)$. Removing vertices of degree at most $a$ preserves the existence of any violation, since deleting such a vertex from a violating set cannot destroy the strict inequality.

For a residual core, minimize a cut in the closure network with a unit source edge to each edge-node, prohibitive arcs from each edge-node to both endpoints, and capacity $a$ from each vertex to the sink. Force one vertex at a time onto the source side by a prohibitive edge. The cut value is $\lvert E\rvert-e(S)+a\lvert S\rvert$, minimized over the anchored sets. A value below $\lvert E\rvert+a$ is precisely a violation.

The removal order partitions the edges into at most as many forests as the degeneracy. For nonempty $d$-regular graphs the whole graph gives the lower bound $\lfloor d/2\rfloor+1$ when $d>0$. The upper bound follows by comparing the complete graph and the degree bound. For every nonempty set $S$ we have

$$
\begin{aligned}
2e(S)&\le\min(\lvert S\rvert(\lvert S\rvert-1),d\lvert S\rvert)\\
     &\le(d+1)(\lvert S\rvert-1).
\end{aligned}
$$

Both structural recognizers were compared against exhaustive small-subgraph calculations on the 511 nonempty $3\times3$ matrices.

**Earlier designs.** The discarded two-sided guard family in [`routers.py`](routers.py) is reproduced by the function `old` in [`verify_guard4.py`](verify_guard4.py). Its masks are additive. Bit 1 adds $BH$, bit 2 adds $G_0 A$, bit 4 removes private-row edges to $H$, bit 8 adds separate two-copy routes to $H$, and bit 16 connects all ordinary rows to the auxiliary clause columns.

The [log](verify_guard4.log) gives exact models for every reported SAT failure, omitting only matched private middle edges whose two indices agree. Include all such pairs whose endpoints are still unused and not designated free.

In particular mask 0 fails on a single contradictory variable with the tip and `c17` free. Removing the dual hub edges can reduce degeneracy but masks 4 through 7 admit other exposed ends. Mask 29 passes one small NO test yet fails with two variables and introduces a $K_{3,3}$.

No theorem relies on a mask passing a finite suite. The one-sided graph of §3 instead promotes each clause row to a route source, blocks the extra choices at the intended pair by $G_0$, and uses $B$ to handle a displaced guard.

**Literature and scope.** The [earlier screen](literature.md) covers the matching baseline. The supplementary searches for sparse and arboricity restrictions again led to [Dean et al.](https://people.computing.clemson.edu/~bcdean/matchability.pdf) on finding a 3-maximal matching and on input-size bounds, with no direct identification of this threshold-four reduction.

The conflict domains in §4.2 use the familiar matching-between-lists condition from [correspondence coloring](https://doi.org/10.1002/rsa.70000). [De Winter, Schillewaert and Verstraete](https://doi.org/10.37236/2831) study large incidence-free point-line sets. Here the sets must also take one choice in each specified domain, and Hall completion requires the additional deletion estimates.

The code and proofs make no claim that the counting, cut or concentration techniques themselves are new. Solver agreement is finite evidence. The runs supply no UNSAT proof files.
