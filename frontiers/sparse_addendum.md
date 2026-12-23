# Unrestricted sparse repair at three and four

Addendum to [the frontier report](report.md), 22 December 2026. All results concern finite simple balanced bipartite graphs with a perfect matching (PM). A size-$n-1$ matching $M$ has one exposed row and one exposed column. An augmentation of cost $j$ has $j$ new edges and graph length $2j-1$. We ask whether some such matching has minimum augmentation cost above $k$, writing $R>k$. The graph has $n$ vertices per shore and $m$ edges. The proofs here are mathematical and the checks are finite experiments. No new Lean verification is claimed.

## 1. Classification obtained

**The main advance is NP-completeness at four on 2-degenerate graphs.** The same instances have arboricity two and exclude $K_{3,3}$ as a subgraph. Their girth is exactly four. The proof controls all possible near-perfect matchings. The result for the intersection with girth at least six therefore remains open here.

| Restriction on the input | Unrestricted $R>3$ | Unrestricted $R>4$ |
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

OPEN means unresolved by this investigation. Sections 2.2 and 2.3 also give polynomial regimes defined by cut size and residual matching choices. The two density conclusions have different, more general hypotheses in §4 below. The $K_{3,3}$ and arboricity conditions are distinct. For instance $K_{3,3}$ itself has arboricity two. The minor exclusion is different again. For prescribed exposed ends, the simultaneous sparse hardness at both budgets in report §5 still applies.

We use forward steps along any graph edge and backward steps on matched edges. A directed walk from a free row to a free column is enough, since a shortest such walk is simple and would have to reverse any matched forward step immediately. Only forward steps are charged. For free $x,y$ with $xy$ absent write $T=M^{-1}(N(x))$ and $U=M(N(y))$. Cost above three is equivalent to no edge in $T\times U$, including matched edges. Indeed, an edge in this rectangle supplies a walk of cost three, or two if it is matched. Every cost-two or cost-three path uses such an edge.

## 2. What one-way structure can do

### 2.1 Exact transfer through the strong components

**Proposition 1.** Fix a PM $P=\{l_ir_i\}$ and put $i\to j$ when $l_ir_j$ is an edge. In each strong component $C$ use both copies of its indices, and let $w_C(i,j)$ be the largest internal cost with free row $l_i$ and free column $r_j$. Every entry exists. To compute the full cost table, take a directed path in the condensation, choose one actual edge for each crossing, and assign an incoming column and outgoing row to each visited component. The initial column and final row are the global free vertices. Each crossing assigns the outgoing row of its source and the incoming column of its destination. The value of the path is the sum of the corresponding internal entries. Maximize over paths and crossing edges, allowing singletons. No path means that free pair is infeasible.

**Proof.** Internal feasibility follows by rotating $P$ on a simple directed path from $j$ to $i$, or deleting a single pair for $i=j$. Compare an arbitrary near-perfect matching to $P$. The symmetric difference has one alternating path from the free column to the free row, together with cycles. Contract the $P$-edges. Cycles stay within strong components, and the path visits components in condensation order without returns. Consequently the only matched edges between components are its chosen crossings. Deleting them leaves exactly the indicated defects on visited components and perfect matchings elsewhere.

Give the components distinct ranks in a topological ordering. A simple augmenting path from the final row to the initial column must traverse every chosen crossing backward. Indeed at any rank cut strictly between the initial and final ranks, exactly one matched edge crosses the cut. This is the only possible downward step, and simplicity forbids using it twice. No upward step across that cut is possible. Outside this range there is no downward crossing, so leaving the range is also impossible. Thus the path decomposes into internal augmentations joined by cost-zero backward steps. Conversely those internal paths concatenate with no repeated vertices. Costs add exactly. Independent optimal internal matchings glued by the selected crossings and $P$ elsewhere attain the sum. $\square$

A longest-path dynamic program has one state per incoming column. For a specified initial column give it value zero. In topological order, maximize arrival value plus internal cost at each possible outgoing row, then propagate that maximum unchanged through each outgoing crossing. Initializing every column at zero computes the unrestricted maximum in $O(m+\sum_C |C|^2)$ time after the internal tables, where $|C|$ counts PM indices. One specified initial column costs the same. Running once per initial column gives all pairs.

At budget three this isolates the difficulty particularly sharply. If any component alone has $R>3$ we are done. Otherwise its internal entries are at most three and can all be computed using the simple prescribed-pair tests at thresholds one and two. These test a PM after deleting the ends and, for two, also the edges between their neighborhoods, with adjacent ends rejected. Hence the only budget-three oracle needed is **unrestricted** on a single strong component. At budget four a component on a multi-component path can instead require a *prescribed* cost-three test. This explains why attaching one component can help a hardness proof at four. A one-way gadget entirely outside the path cannot affect the repair, and inside any one component every row-column pair is feasible. These facts limit attempts to rule out internal free pairs by orienting connections.

The [component checker](verify_components.py) recomputes the table by enumeration of all near-perfect matchings and compares it with the transfer algorithm. [Results](verify_components.log) cover 4,585 graphs, all labeled matrices with the identity diagonal through side four plus 420 samples. All 61,124 feasible and 20,405 infeasible pairs agree.

### 2.2 A matching cut algorithm at three

**Proposition 2.** For a fixed nonadjacent feasible pair $x,y$, let $H=G-\{x,y\}$ have shores $L',R'$ and put $A=N_G(x)$, $B=N_G(y)$. Define
$$
g(x,y)=\min\{|J|-|I|: I\subseteq L'\setminus B,\ A\subseteq J\subseteq R',\ N_H(I)\subseteq J\}.
$$
This quantity is computable by a single minimum cut. For fixed $g$ there is a polynomial-time test at threshold three, even on dense graphs. With $c$ cross edges at a minimizing cut and $T$ the time for a bipartite PM test, one bound per pair is
$$
O\left(T+n(m+n)+\binom{c}{g}(n^2+m+T)\right).
$$
Thus this is XP in the maximum such minimum over eligible pairs.

**Proof.** First discard adjacent pairs and pairs whose deletion has no PM. Find a PM of $H$. Use arcs of capacity $n+1$ from a source to $A$, from $B$ to the sink and on every edge of $H$ from row to column. Add capacity-one reverse arcs on this PM. The source side of a minimum cut gives exactly the allowed $I,J$ because a cut of value at most $n-1$ exists. No row in $I$ is matched outside $J$. Hence exactly $|J|-|I|$ PM edges enter $J$ from outside $I$, for **every** PM. Unit path augmentation takes at most $n-1$ iterations.

Enumerate all $g$-edge matchings $F$ in $(L'\setminus I)\times J$ of $H$, rejecting repetitions of endpoints. Delete their endpoints and forbid all remaining crossings. Set
$$
T_0=\{u:uv\in F,\ v\in A\},\qquad U_0=\{v:uv\in F,\ u\in B\}.
$$
Test the rectangle in the original graph on $T_0,U_0$. If nonempty reject this branch. When a residual matching edge would assign a mate to a column of $A$, forbid that edge if its row sees $U_0$. When it would assign a mate to a row of $B$, forbid it if its column sees $T_0$. Test for a residual PM. All other row mates of $A$ lie in $I$ and all other column mates of $B$ lie outside $J$. There is no edge between them. These are therefore exactly the restrictions needed for the rectangle criterion. Precomputing the two forbidden neighborhoods gives the stated bound. $\square$

The same reasoning gives another useful bound. If either end has degree at most a fixed $d$, enumerate just its distinct mates in at most $n^d$ ways, check fixed conflicts and apply the same opposite-side edge deletions. Thus at three any remaining hard pair must have two large neighborhoods. Bounded degeneracy alone gives no such endpoint bound.

**Sharp obstruction to using a constant cut.** Take $t\ge2$ internally disjoint five-edge paths $x-a_i-u_i-v_i-b_i-y$ and no further edges. The graph is planar by drawing the paths as disjoint arcs between the two ends, has girth ten, is 2-degenerate by removing path interiors first, and has a PM by taking one entire alternating path matching and matching the other interiors internally. For the specified pair $x,y$ the cut value is $t$. Every arm carries its own unit of flow along $a_i,u_i,v_i,b_i$ in the cut network, and the source-side columns $A$ alone attain $t$. Even deleting direct edges $B\times A$ cannot help since none exist.

Nevertheless $R=3$. The obvious matching of all interiors exposes $x,y$ at distance five. In any near-perfect matching, select the arms using a matched edge at either hub. There are at most two. Any arm with one such edge has an odd number of remaining interior vertices and requires at least one free vertex. Any arm with no such edge and an interior hole requires at least two free vertices. If a hub is free it already accounts for one hole. Consequently two arms suffice to contain the matched hub edges and both holes, adding an arbitrary other arm if needed. They induce a ten-cycle with a near-perfect matching. Its two arcs between the holes are alternating, and the shorter has at most five edges. This proves the upper bound.

[Cut experiments](verify_cut.log) compare [the algorithm](verify_cut.py) to full enumeration on 14,453 pairs, separately minimizing over all admissible inner row sets on feasible nonedges. The bundle checks use $t=2,3,6,12,24$ and both unrestricted SAT backends.

### 2.3 A different parameter at three, using 2-SAT

There is a second algorithm that tolerates arbitrarily many crossings. Fix a nonadjacent pair $x,y$. Delete the two ends and all edges $B\times A$ in the notation of §2.2. These edges would give a two-step repair if matched. Reject the pair if no PM remains. Contract any remaining PM and form the strong components as in §2.1, now in this **residual** graph. Every residual PM is an independent choice of one PM per component, since the symmetric difference with the fixed PM consists of cycles. Cross-component edges are never used as matching edges. Keep the entire original graph for testing conflicts, including these edges.

For each component let $r_C$ be the cycle rank of its uncontracted induced bipartite graph, namely its edge count minus its vertex count plus one. Define
$$
\rho(x,y)=\sum_{C:\,r_C\ge2} r_C .
$$
**Proposition 2a.** The fixed-pair test takes $O(2^{\rho(x,y)}(n^2+m+T))$ time. In particular unrestricted decision is FPT in the maximum of this parameter over feasible residual tests. It is polynomial when every component has at most two PM choices, even when there are exponentially many global PMs.

Every internal edge belongs to a PM because every nonloop arc is on a directed cycle, and flipping the associated alternating cycle uses that edge. With at most two PMs the union is either one edge or an alternating cycle, by connectivity and the degree bound two in the union. Conversely a connected graph of cycle rank $r$ has at most $2^r$ PMs. To enumerate them choose any subset of the $r$ non-tree edges as the non-tree part of the matching, reject repeated endpoints, delete their endpoints, and use only the spanning tree edges in the remainder. The forest has at most one PM, found by repeatedly matching a leaf or rejecting an isolated vertex. This proves the equivalence of binary choices and $r_C\le1$.

Enumerate one PM on each component of rank at least two. For each simultaneous choice give every two-option component a Boolean variable and keep singleton choices fixed. Membership of a row in $T$ and of a column in $U$ from §1 is now a constant or a literal, since it is determined by that vertex's component alone. For every original edge $uv$ impose $(u\notin T)\lor(v\notin U)$. These are exactly the rectangle constraints, including within-component and constant cases. Solve 2-SAT by its implication graph. Enumerating all non-tree bits of the larger components at once costs at most $2^\rho$ branches. Binary component tables can be built once in linear total time. This proves the bound. It gives a polynomial test on the five-edge bundles, where every eligible residual PM component for the hub pair is a singleton edge.

The [binary-choice checker](verify_binary.py) uses independent full PM enumeration inside each small component and checks the rank bounds directly. Its [14,453 pair comparisons](verify_binary.log) include 716 viable rank-parameter-zero tests and positive parameters through eleven. The unrestricted SAT checks on the bundles are in [the cut log](verify_cut.log). There is no bound here on $\rho$ for the full sparse classes.

## 3. Hardness at four with degeneracy two

**Theorem 3.** Deciding unrestricted $R>4$ on connected balanced bipartite PM graphs of degeneracy two is NP-complete. The reduction has arboricity two, excludes $K_{3,3}$ as a subgraph, has girth four and distinguishes $R=4$ from $R=5$. Every cost-five matching exposes the same designated ends.

### 3.1 Formula and graph

Reduce from 3-SAT. Remove tautological clauses, repeated literals and unused variables, handling trivial instances separately. Use nonempty formulas with $v\ge1$ variables, $c\ge1$ clauses of lengths one through three, and $l$ occurrences. To obtain the required occurrence bounds, replace the $t$ occurrences of each variable by different clones, retaining signs. For $t\ge2$ add the $t$ binary clauses $\neg X_i\lor X_{i+1}$ cyclically on those clones. They enforce equality since one true value forces all, and both constant assignments work. For $t=1$ add nothing. Now each variable appears at most three times, with at most two occurrences of either sign and at least one sign occurring at most once. Each clause still contains distinct variables. Use $v,c,l$ for the resulting counts.

Here is the entire base graph. The labels agree with [guard4.py](guard4.py), up to typography and zero-based indices. The row $G_0$ below is named G in the code.

* Make truth rows $t_i^0,t_i^1$, clause rows $b_j$ and literal columns $l_{jr}$, one per occurrence. Put the truth rows in $W$. Initially the literal columns form $Z'$. If $l>c+v$, add $l-c-v$ filler rows to $W$. If $l<c+v$, add $c+v-l$ filler columns to $Z'$. Thus $|W|+c=|Z'|+v$.
* Put $D=W\cup\{b_j\}$ and $Z=Z'\cup\{z_1,\ldots,z_v,z,H\}$. The new columns are all distinct. In particular $|Z|=|D|+2$.
* Add rows $x,G_0,B,p$, columns $q,y$, and one row $s_i$ and column $a_i$ per variable. Put edges $xq,G_0q,Bq,py,pH$, and every edge from $B$ to $Z$.
* Column $a_i$ sees precisely $x,s_i,t_i^0,t_i^1$. Add $s_iH,s_i z_i$. Row $b_j$ sees $y$ and all its literal columns. Each literal column also sees the truth row making its occurrence false.
* For every $(u,w)\in D\times Z$, including pairs with a direct edge, make **two** disjoint copies of a new column $\alpha$ and row $\gamma$. Put
$$
u\alpha,\quad G_0\alpha,\quad \gamma\alpha,\quad \gamma w .
$$
Private names are never reused. There are no other base edges.
* For the final graph add just the path $x-q_*-x_*$, with a new column and row. Its role is to shift a prescribed cost-four witness to cost five. The control of all other pairs comes from the new base graph.

The base is balanced, since $|D|+4+v=|Z|+2+v$. The final side size is $|D|+v+5+2|D||Z|$. All edges are explicit and constructing the graph takes quadratic time in formula length. Every member of $D$ is connected to every member of $Z$ by a path. All other vertices are attached to this connected part by the listed edges, including the private pairs and the final pendant path.

### 3.2 Graph class

Remove the pendant path from its tip, then every $\gamma$ of degree two, then every $\alpha$ with remaining neighbors $u,G_0$. Remove $G_0$, then $q$, and remove $p$. Remove all $z_i$ (neighbors $B,s_i$), $z$ and any filler columns or isolated filler rows. Now $s_i$ has at most $H,a_i$ left, so remove all $s_i$, then $H$. Keep $x$ until after removing the variable ports. At each variable the truth row of the less frequent sign of conflict has at most one literal edge and its $a_i$ edge. Remove this truth row. Column $a_i$ now has at most $x$ and the other truth row. Remove it, then the second truth row which has at most two conflicts. After the ports are gone, remove $x$. Each literal column now has at most $B,b_j$, and after removing these columns all remaining vertices form a forest. This is a degree-two removal order. A four-cycle $u-\alpha_1-G_0-\alpha_2-u$ witnesses girth four and degeneracy at least two. The two-forest argument from report §5.1 gives arboricity at most two, and the cycle excludes arboricity one. A subgraph $K_{3,3}$ would have minimum degree three.

### 3.3 The prescribed test

Let $x,y$ be exposed in the base. Then $pH$ is matched. If $q$ were matched to $B$, the edge $BH$ would give an augmentation costing three. Thus a matching surviving three rounds has $G_0q$. For the same reason $s_i$ cannot be matched to $a_i$, since $s_iH$ exists. Each $a_i$ therefore chooses a truth row. No $b_j$ can be matched to any $\alpha$, since $G_0$ sees every $\alpha$. Hence each $b_j$ chooses one of its own literals. No chosen truth row can falsify a chosen literal by the rectangle criterion. These choices give a satisfying assignment.

Conversely choose any assignment and any one literal per clause. Match the chosen truth rows to $a_i$, the $b_j$ to their chosen literals, and use $G_0q,Bz,pH,s_i z_i$. The remaining rows in $D$ and columns in $Z$ have equal number by balance. Pair them by any bijection, using the outer edges $u\alpha,\gamma w$ of one private copy per pair. Use middle edges on every other copy. This exposes just $x,y$. There are no matched edges from $N(y)$ to $N(x)$. The rectangle has an edge exactly when a chosen literal is false. So the cost is three in that case and above three otherwise. In any case one unused copy ending at $H$ gives the walk through $q,G_0,\alpha,\gamma,H,p,y$ of cost four, since $H$ was already used by $p$. Augmentation proves existence of a base PM even for unsatisfiable inputs. Extend it with the last pendant edge to get a PM of the final graph.

### 3.4 Uniform repair bounds

We prove for the **base** that every near-perfect matching has cost at most four, and that an exposed $x$ with any exposed column other than $y$ has cost at most three. No choice of a matched edge is assumed. In the proof we can exclude an exposed adjacent pair, which already costs one.

**Routes.** Fix $w\in Z$ such that no private row ending at $w$ is free. From any row in $D\cup\{G_0\}$ we can reach $w$ within two forward steps. Use the two copies for that source and $w$, taking any source in $D$ when starting at $G_0$. In each copy the row $\gamma$ is matched either to its private column or to $w$. At most one $\gamma$ can be matched to $w$, so a middle matched edge gives the desired route.

If the free row is not a private $\gamma$, every route just described exists. If the free row is a private $\gamma_0$ with endpoint $w_0$, it reaches its own $\alpha_0$ and hence a row in $D\cup\{G_0\}$ at cost one, because $\alpha_0$ cannot be free. From that row every route to $w\ne w_0$ exists, and the original free row sees $w_0$ directly. Thus from the free row in this case **every** $w\in Z$ is reached within three steps. This is all that is required.

**All target columns other than $y$.** A free member of $Z$ needs no extra step once reached. Each other possible target apart from $y$ can be entered from some $w\in Z$ at one additional forward step.
* If $\alpha$ is free, its $\gamma$ is matched to the corresponding $w$, or the adjacent free pair already succeeds.
* If $q$ is free then $B$ is matched in $Z$, unless $B$ is the free adjacent row.
* If $a_i$ is free then $s_i$ is matched to $H$ or $z_i$, unless again adjacent and free.

**The start at $x$.** A free $a_i$ or $q$ immediately succeeds. Otherwise $q$ is matched to $B$ or $G_0$. In the first case $x$ reaches all $Z$ within two steps, and a free $\alpha$ by step three. In the second case $x$ reaches every $\alpha$ within two steps and all $Z$ by three, using the intact-copy argument. If $y$ is free, $pH$ is matched and the last step from $p$ succeeds by four. The argument for non-$y$ columns also works from a reached $x$ matched to some $a_i$, as long as the free row is not private. It uses only the edge to $q$ unless the target is an immediate neighbor.

**Other free rows.**
* From $D$ or $G_0$ the two-step routes suffice. From $B$ all $Z$ are immediate. A free private row has the three-step guarantee above.
* From $p$, a matched $y$ leads in one step to a clause row. If $y$ is free the repair is immediate.
* From $s_i$, either $a_i$ is free or its mate is a truth row or $x$. In the truth case all $Z$ are reached by three. For a mate $x$ and non-$y$ target use the preceding paragraph at extra cost one. If $y$ is free and $p$ is matched, the edge $s_iH$ and $pH$ finish within two.

Whenever $y$ is the free column, either $p$ is free or $pH$ is matched. Reaching $H$ therefore suffices with one more step. Together these cases prove both bounds.

### 3.5 Returning to unrestricted cost four

A matching of cost above four cannot leave $q_*$ free because the pendant tip would then also be free. If $q_*$ is matched to the tip, restriction gives a near-perfect base matching with the same free ends and an available repair within four. Otherwise $q_*$ is matched to $x$, the tip is free, and deleting the added path exposes $x$ in the base. Every simple augmentation starts with the two pendant edges and then follows a base augmentation. The exact shift is one. The uniform bounds force the other end to be $y$ and the prescribed test forces satisfiability. Conversely lift the successful prescribed matching by matching $xq_*$ and exposing the tip. A false formula gives $R=4$ by lifting any assignment, and a true one gives $R=5$. This completes the proof, with membership in NP by alternating search.

### 3.6 Adversarial checks and the failure at three

[The main script](verify_guard4.py) and [log](verify_guard4.log) include 12 symbolic tests over three incidence patterns, 12 concrete tests before and after cloning, 436 direct lifts with checked exact costs, and the earlier designs and negative controls. The symbolic solver chooses all literal signs and every matching edge. On NO queries it must falsify a clause for every possible truth assignment. The wrong-end query forbids just the designated pair. The largest cloned NO graph had 2,221 vertices per side and 8,853 edges. Both engines returned UNSAT for an unrestricted cost above four there.

Simply omitting the tip fails at three. For $(X)\land(\neg X)$ the solver finds cost four from $p$ to $\alpha_{38}$. In code names the nondefault matched edges are
~~~text
B q   x a0   s0 H   b0 y   t0.0 c4   r4 f0   G c12
r12 l0.0   t0.1 c18   r18 z0   r38 l1.0   b1 c45   r45 z
~~~
Add all private middle edges on still unused endpoints. The column marked free is of course excluded. The clause rows can use private columns once $G_0$ is displaced. Conversely removing the guarding edges $G_0\alpha$ from the final construction lets the same false formula expose the tip and $\alpha_{19}$ at cost five. These are exact counterexamples, not limitations inferred from a failed search.

In fact the failure at three is systematic on **every** base in §3. Choose a truth row $u$ for the first variable. Use $xa_1,s_1H,b_1y,Bq$ and $s_i a_i$ for all other variables. Expose $p$ and the private column $\alpha$ of one copy for $(u,z)$, matching its $\gamma$ to $z$. Match $G_0$ to the private column of a copy for $(u,z_1)$ and match its private row to $z_1$. Pair all $D\setminus\{b_1\}$ to $Z\setminus\{H,z,z_1\}$ by private paths and match unused middle edges. The sizes agree and none of these paths is already used. The mates of $N(p)$ are $s_1,b_1$. The mates of $N(\alpha)$ are $z$ and two private columns with source $u$. Neither $s_1$ nor $b_1$ sees any of those three columns. Thus the cost is exactly four. The [direct construction](verify_moved_holes.py) checks [all 276 sign choices](verify_moved_holes.log) of the test patterns and two cloned cases. This obstruction is independent of the earlier private-path counterexample in report §5.4.

## 4. Four-cycle-free graphs and dense routing

The two effects below go in different directions. At cost four, a large enough degree forces a quick repair for every matching. At cost three there is room to choose mutually avoiding mates, even at very high density. The completion of these choices is a separate Hall problem.

### 4.1 An upper bound at four

**Proposition 4.** A $C_4$-free bipartite PM graph of minimum degree $d$ and side size $n\le d(d+1)$ satisfies $R\le4$.

For a matching surviving four rounds, take the mate sets $T,U$ from §1. Each has at least $d$ vertices. Any $d$ rows see at least $d^2-\binom d2=d(d+1)/2$ columns by truncating inclusion-exclusion after the pair terms, since two rows share at most one neighbor. The dual bound holds for columns. All of $N(T)$ and $N(U)$ must be matched, and no matched edge can join them, since otherwise the forward search from $x$ and backward search from $y$ join in cost at most four. Counting disjoint sets of matched edges gives $n-1\ge d(d+1)$, a contradiction. $\square$

### 4.2 A lower bound at three

**Theorem 5.** If a balanced $C_4$-free graph has minimum degree $d\ge10^4$ and $n\le 3d^2/2$, there is a near-perfect matching of cost above three. Under the PM promise this gives $R>3$. Combined with Proposition 4 it gives $R=4$ for $n\le d(d+1)$ in this degree range.

**Choice of ends.** Choose $x$ of minimum degree, transposing the shores if necessary. Counting pairs of neighbors shows $n\ge d(d-1)+1$ and the mean degree on either shore is at most $(1+\sqrt{4n-3})/2<1.3d$. Indeed the sum of the binomial coefficients $\binom{\deg u}{2}$ over either shore is at most $\binom n2$, and convexity gives the mean bound. At least $0.35n$ columns have degree at most $2d$, so one of these, $y$, is not adjacent to $x$. The proof below works for any nonadjacent ends each of degree at most $2d$.

Put $A=N(x)$ and $B=N(y)$. For each $a\in A$ take a domain of $d-2$ possible row mates from $N(a)\setminus(B\cup\{x\})$. There are enough since $a$ and $y$ share at most one row. For each $b\in B$ take $d-2$ possible column mates from $N(b)\setminus(A\cup\{y\})$. Domains on each shore are pairwise disjoint, since all the defining vertices on that side already share the special end. Between a row domain and a column domain the conflict edges form a partial matching. A row outside $B$ has at most one neighbor in the column domain of $b$, or it shares two neighbors with $b$. The dual argument gives the other degree bound.

**Choose mates.** Draw one independent uniform row per $a$ to get $T$. In any particular column domain let $Q$ count choices not adjacent to $T$. Each option survives with probability at least $(1-1/(d-2))^{2d}$, so
$$
\mathbb E Q\ \ge\ (d-2)\left(1-\frac1{d-2}\right)^{2d}\ge d/9.
$$
For the last bound use $\log(1-1/(d-2))\ge-1/(d-3)$ and $d\ge10^4$. Changing one draw can change the count by at most one, as each draw forbids at most one option. The [bounded differences inequality](https://www.stat.cmu.edu/~arinaldo/Teaching/36710/F18/Scribed_Lectures/Sep24.pdf#page=1) gives $\Pr(Q<d/18)\le\exp(-d/324)$. Thus except with probability at most $2d\exp(-d/324)$ all domains retain at least $d/18$ choices. On success choose one of these uniformly and independently per $b$ to get $U$. This guarantees the empty rectangle.

**Control deletion losses.** Each column outside $A$ sees at most one row in each row domain. Likewise each row outside $B$ sees at most one column per column domain. With $t=\lceil d/12\rceil$ the probability a fixed such column loses at least $t$ neighbors to $T$ is at most $\binom{2d}{t}(d-2)^{-t}$. For a fixed row and $U$, conditional on any successful first stage, the bound is $\binom{2d}{t}(18/d)^t$. Both are at most $(432\mathrm e/d)^t$ by $\binom{2d}t\le(2\mathrm e d/t)^t$. A union bound gives total failure probability at most
$$
2d\exp(-d/324)+3d^2(432\mathrm e/d)^{\lceil d/12\rceil}<1/2.
$$
At $d=10^4$ the first term is below $10^{-8}$ and the second is bounded by $3\cdot10^8(0.12)^{833}$. The continuous bounds replacing the exponent by $d/12$ decrease thereafter by logarithmic differentiation.

**Complete the matching.** Remove $x,y,A,B,T,U$. The residual shores have the same size $n'$. Each residual vertex loses at most one neighbor to the opposite special neighborhood by four-cycle-freeness, none to the corresponding free end, and at most $t-1$ to the selected mates. Its degree is at least $D=d-t\ge0.9d$. In a four-cycle-free graph of minimum degree $D$, any $s\ge1$ vertices on a shore have at least
$$
\frac{sD^2}{D+s-1}
$$
neighbors. To see this, keep exactly $D$ edges from each selected vertex. The resulting neighbor degrees have sum $sD$ and sum of squares at most $sD+s(s-1)$ by counting common neighbors. Apply Cauchy–Schwarz. This expansion is at least $s$ for $s\le D^2-D+1$, which here covers $s\le(n'+1)/2$. It holds on both shores. Any larger violating set would leave at least $n'-s+1$ vertices on the opposite shore with all neighbors in a set of size $n'-s$. Choosing exactly $n'-s+1$ of them contradicts the small-set bound. Thus Hall gives a residual PM. Together with the chosen mates it gives the desired cost by the rectangle test. $\square$

The threshold is conservative. The decision on this class is constant once the numerical promise is known. The proof also gives an expected polynomial-time witness algorithm by repeating the two sampling stages and checking the residual PM, with success probability at least one half per trial. The count estimates depend on density and minimum degree. They cannot be substituted for a proof on arbitrary $C_4$-free graphs.

### 4.3 Projective planes and an attempted sparse substitute

A [projective plane of order $q$](https://mathweb.ucsd.edu/~jverstra/incidence-free.pdf#page=3) has $q^2+q+1$ points and equally many lines, with degree $q+1$ in the incidence graph. Distinct lines meet once, so the graph is four-cycle-free. Regularity gives a PM by edge counting in Hall's inequality. Proposition 4 applies at every order. Theorem 5 shows that for $q\ge9999$ the worst cost is exactly four. A large projective plane therefore **fails as a universal cost-three router** even before attaching any gadgets. No inference about all possible attachments follows.

[Plane experiments](verify_planes.log) use [homogeneous coordinates](verify_planes.py) over prime fields and the four-element field. At orders 2 and 3 the unrestricted threshold-three SAT tests are UNSAT. At orders 4, 5, 7, 11, 13 and 17 they are SAT. By Proposition 4 all six positive cases have $R=4$. Independently, 500 trials per order select mates for a specified nonincident pair and solve residual PM exactly. The six positive orders yielded respectively 38, 91, 300, 488, 496 and 500 complete cost-four witnesses. No assertion is made for untested intermediate orders on the basis of sampling. At four, the [forward encoding](verify_router_checks.log) returned UNSAT on order 4 and reached the CaDiCaL conflict cap on order 5, where Glucose returned UNSAT. A [second formulation](verify_plane_dual.py) propagates two steps backward from the freely chosen column as well. It forbids a meeting with a row forward-reachable in two steps or with the free row. Either meeting gives a repair within four, so these added implications preserve every genuine witness. With the larger conflict budget [both solvers returned UNSAT](verify_plane_dual.log) on order 5. For larger tested orders the upper bound relies on the proof in Proposition 4. The tests at three leave both ends free in all orders.

One direct attempt to maintain girth six in the sparse construction used the base of report §5 with only one private path per ordinary nonedge. For every target $v$ with at least one such path, add a private column $Q_v$ adjacent to $x$ and a new row $G_v$, and connect $G_v$ to all private columns on paths ending at $v$. Attach the single two-edge path at $x$. No row other than $G_v$ shares two of those private columns, since there is at most one per source for a fixed target. No old row shares a private column and $Q_v$ with $G_v$, and distinct guards share no columns. This preserves girth at least six. Remove the pendant vertices, then all $Q_v$, then the private path rows and columns and the guards, and finally the old base in its previous order. This proves degeneracy at most two. To see PM existence, make the old port choices, complete the remaining ordinary pairs as before and use every $G_v Q_v$. A selected truth row and selected literal column are either adjacent or have an unused middle edge on their path because both endpoints were used at ports. Hence the prescribed pair can be augmented and a PM exists.

The obstruction moves to the guard columns. The [exact counterexample](verify_boundaries.log) on $(X)\land(\neg X)$ has 27 vertices per side, girth six, degeneracy and arboricity two. It exposes the private row r21 and guard column Qv0 at cost five. In the names of [the script](verify_boundaries.py) the nondefault matched edges are
~~~text
x a0    b0 y    b1 a1    b2 a2    t0.1 l2.0    t0.0 c6
r6 z0   r9 v0   u1 c21   u2 c33   r33 l1.0    sx0 px0
Gl2.0 Ql2.0    Gz0 Qz0    Gv0 c9    Gl1.0 Ql1.0
~~~
Use the remaining available middle edges. Displacing Gv0 onto c9 forces r9 onto v0. The free row must pay to enter the ordinary part, and the reverse search from the guard column can also require two steps. Thus replacing a shared guard by target-specific guards loses the uniform cost bound.

## 5. A high-girth polynomial regime

**Proposition 6.** At girth strictly greater than $4k-2$ there is a polynomial algorithm for the unrestricted problem. In bipartite graphs girth at least $4k$ suffices.

For any proposed free pair there is at most one simple path of length at most $2k-1$. Two distinct such paths would contain a cycle in their union of length at most $4k-2$. Find the shortest path by BFS. If absent or too long, test a PM after endpoint deletion. If it is a single edge, reject the pair. Otherwise the path augments exactly when all its even-position edges, numbering from one, are matched. Every odd-position edge is then forced unmatched by the free ends or an incident matched edge. Test the endpoint-deleted graph with each even-position edge separately forbidden and accept if any test succeeds. This costs $O(n^2(n+m+kT))$ with $T$ the PM cost. The [finite checks](verify_boundaries.log) compare 100 such decisions to unrestricted SAT, including 26 YES at three and 15 YES at four. At girth ten and budget three the five-edge bundle shows exactly why uniqueness can fail.

## 6. Reproduction, adversarial checks and limits

Use the environment in report §6 with CPython 3.12.13, the [pinned libraries](requirements.txt) and assertions enabled. From this directory the following PowerShell loop runs the additional scripts.

~~~powershell
$tests = @("verify_components","verify_cut","verify_binary","verify_guard4","verify_moved_holes",
           "verify_boundaries","verify_planes","verify_router_checks","verify_plane_dual")
foreach ($test in $tests) {
    python3.12 -B -u ($test+".py") | Tee-Object -FilePath ($test+".log")
    if ($LASTEXITCODE -ne 0) { throw $test }
}
~~~

**SAT.** [common.py](common.py) chooses matched edges and both exposed vertices with exactly-one constraints and propagates alternating reachability. Every actual walk forces the appropriate labels, while exact reachability extends any valid matching. Thus overestimating reachability cannot create a false positive or remove all encodings of a true witness. Each satisfying model is checked by direct alternating BFS. The constructions are tested with both CaDiCaL 1.9.5 and Glucose 4. The searches do not pin a free pair. The extra wrong-pair run disallows just the intended simultaneous pair. Every signed input generated in the three symbolic patterns is also separately audited for graph properties in [verify_router_checks.py](verify_router_checks.py). The 276 sign choices use fixed clause incidence patterns. A [repeat audit](verify_router_fast.log) with the optimized triple counter gives the same counts. The unsplit cases include formulas that need cloning for the promised degeneracy. The SAT results and the class checks address different questions.

**Structure.** [audit_sparse.py](audit_sparse.py) records in order the side size, edge count, maximum degree, girth, degeneracy, arboricity, presence of a $K_{3,3}$ subgraph, PM, planarity and connectivity. It uses bipartite maximum matching, NetworkX core decomposition and planarity, and either an exhibited pair of common neighbors or a shortest-cycle computation. The $K_{3,3}$ test counts triples of opposite neighbors. To avoid generating all triples of two giant hubs, count triples on the other vertices and add the two hub memberships directly. Any three vertices have at least one outside those hubs. Girth above four already rules out $K_{3,3}$.

The arboricity calculation uses [Nash-Williams' forest decomposition theorem](https://doi.org/10.1112/jlms/s1-39.1.12). For a proposed bound $a$, every nonempty set $S$ must satisfy $e(S)\le a(|S|-1)$. Removing vertices of degree at most $a$ preserves the existence of any violation, since deleting such a vertex from a violating set cannot destroy the strict inequality. For a residual core, minimize a cut in the closure network with a unit source edge to each edge-node, prohibitive arcs from each edge-node to both endpoints, and capacity $a$ from each vertex to the sink. Force one vertex at a time onto the source side by a prohibitive edge. The cut value is $|E|-e(S)+a|S|$, minimized over the anchored sets. A value below $|E|+a$ is precisely a violation. Degeneracy is an upper bound by the removal-order forest argument. For nonempty $d$-regular graphs the whole graph gives the lower bound $\lfloor d/2\rfloor+1$ when $d>0$. The upper bound follows from $2e(S)\le\min(|S|(|S|-1),d|S|)\le(d+1)(|S|-1)$. Both structural recognizers were compared against exhaustive small-subgraph calculations on the 511 nonempty $3\times3$ matrices.

**Earlier designs.** The discarded two-sided guard family in [routers.py](routers.py) is reproduced by the function old in [verify_guard4.py](verify_guard4.py). Its masks are additive. Bit 1 adds $BH$, bit 2 adds $G_0 A$, bit 4 removes private-row edges to $H$, bit 8 adds separate two-copy routes to $H$, and bit 16 connects all ordinary rows to the auxiliary clause columns. The [log](verify_guard4.log) gives exact models for every reported SAT failure, omitting only matched private middle edges whose two indices agree. Include all such pairs whose endpoints are still unused and not designated free. In particular mask 0 fails on a single contradictory variable with the tip and c17 free. Removing the dual hub edges can reduce degeneracy but masks 4 through 7 admit other exposed ends. Mask 29 passes one small NO test yet fails with two variables and introduces a $K_{3,3}$. No theorem relies on a mask passing a finite suite. The one-sided graph of §3 instead promotes each clause row to a route source, blocks the extra choices at the intended pair by $G_0$, and uses $B$ to handle a displaced guard.

**Literature and scope.** The [earlier screen](literature.md) covers the matching baseline. The supplementary searches for sparse and arboricity restrictions again led to [Dean et al.](https://people.computing.clemson.edu/~bcdean/matchability.pdf) on finding a 3-maximal matching and on input-size bounds, with no direct identification of this threshold-four reduction. The conflict domains in §4.2 use the familiar matching-between-lists condition from [correspondence coloring](https://doi.org/10.1002/rsa.70000). [De Winter, Schillewaert and Verstraete](https://mathweb.ucsd.edu/~jverstra/incidence-free.pdf) study large incidence-free point-line sets. Here the sets must also take one choice in each specified domain, and Hall completion requires the additional deletion estimates. The code and proofs make no claim that the counting, cut or concentration techniques themselves are new. Solver agreement is finite evidence and no UNSAT proof files or Lean proofs are supplied.
