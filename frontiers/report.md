# Short augmentations at the surplus boundary and in sparse graphs

## Foreword

Can a matching fall one edge short of perfect and still resist every repair that adds at most $k$ edges? In a balanced bipartite graph with a perfect matching, the answer depends on how neighborhoods grow and where the two uncovered vertices can lie. We ask whether such a matching exists, first for fixed positive $k$ and then with $k$ as a parameter.

An *augmenting path* joins two distinct free vertices, visits no vertex twice and alternates between new and matched edges, starting and ending with new edges. Its cost counts the new edges. Write $\ell(M)$ for the least cost for $M$, or $+\infty$ if there is no augmentation. A path of cost $j$ has $2j-1$ edges.

**Example.** On the path $1,2,3,4$ the middle edge alone has cost two. Replacing it by the two end edges gives a perfect matching (PM). Adding the edge from 1 to 4 drops the cost to one. In the bipartition with rows 1 and 3, the first row now reaches both columns in one step.

For $n\ge1$ vertices on each shore let $R(G)$ be the largest $\ell(M)$ among matchings of size $n-1$. Call these matchings *near-perfect*. In the example $R$ falls from two to one, since after the addition every possible free pair is adjacent. Our unrestricted question is whether $R(G)>k$. The prescribed version fixes the free row and column as part of the input.

### Proof overview

**Track 1. Neighborhood surplus.** If every nonempty row set gains at least $r$ neighbors beyond its size until it reaches the whole opposite shore, each failed repair round adds at least $r+1$ rows. At $n=ks+1$ and $r=s-1$ there is no room to spare. [Theorem 1](#22-a-weighted-implication-system) encodes a balanced biclique in those tight rounds. Weighted groups absorb any fixed additive slack, giving hardness in every residue class.

**Track 2. Bounded degree.** In general graphs let $\nu$ be the maximum matching size and $\delta$ the number of vertices it leaves free. We ask for a matching of size at most $\nu-a$ resisting cost $k$. First [fix the free vertices](#31-exposed-sets-and-completion) and complete a local choice. Then [bound how many vertices must change](#32-fpt-with-the-deficit-as-parameter) from one maximum matching. This gives fixed-parameter tractability in $\Delta+k+a+\delta$, where $\Delta$ is maximum degree.

**Track 3. Planarity and sparsity.** In a bipartite PM graph, fixing the free column either reveals a distant feasible row or [confines the search to a closed part](#4-localization-by-a-perfect-matching) inside a small ball. Planarity bounds its treewidth, giving polynomial time for fixed $k$. The [sparse construction](#5-a-sparse-reduction-and-its-limits) shows NP-completeness even on four-cycle-free 2-degenerate PM graphs for fixed $k\ge5$, or $k\ge3$ with prescribed ends.

**Sparse update.** The [addendum](sparse_addendum.md) proves unrestricted hardness at four for 2-degenerate graphs, including simultaneous arboricity two and exclusion of $K_{3,3}$. It also gives exact component transfer, a cut algorithm at three, and high-girth and dense four-cycle-free results.

## 1. Results and conventions

All graphs are finite and simple. Write $N=\lvert V\rvert$ and $m=\lvert E\rvert$, and put $\delta=N-2\nu$. A matching is $k$-maximal if $\ell(M)>k$. Write $\beta_k$ for its minimum possible size. We use integers $k\ge1$ and $a\ge0$. On the empty graph the existential near-perfect question has answer NO.

The surplus of a balanced bipartite PM graph is the greatest $r\in[0,n-1]$ for which every nonempty row set $S$ has at least $\min(n,\lvert S\rvert+r)$ neighbors. Unless stated otherwise, rows about $R$ assume a balanced bipartite graph with a PM. Restrictions within a hardness row hold simultaneously.

The four sparse restrictions are absence of $C_4$, degeneracy at most two, arboricity at most two and absence of $K_{3,3}$ as a subgraph.

Put $r_{\max}=\lfloor(n-1)/k\rfloor-1$. This is the largest surplus that the counting argument permits for a YES instance.

| Setting | Decision | Result |
|---|---|---|
| PM bipartite, $k=1,2$ | $R>k$ | P by the baseline |
| Surplus above $r_{\max}$ | $R>k$ | Always NO |
| Exact surplus $r_{\max}-d$, fixed $d\ge0$ | $R>k$, fixed $k\ge3$ | NP-complete in each residue class of $n\bmod k$ |
| Exact surplus $\lfloor n/k\rfloor-c$, fixed $c\ge2$ | $R>k$, fixed $k\ge3$ | NP-complete |

**Algorithmic bounds**

| Input and decision | Time or parameter |
| --- | --- |
| General graphs of maximum degree $\Delta$, $\beta_k\le\nu-a$ | FPT in $\Delta+k+a+\delta$ |
| Bipartite PM graphs of maximum degree $\Delta$, $R>k$ | One PM call plus $f(\Delta,k)N$ time |
| Planar bipartite PM graphs, $R>k$ | $2^{O(k\log(k+1))}N^2$ |
| Bipartite PM graphs of treewidth $w$, $R>k$ | $2^{O((w+1)\log(k+1))}N$ |

For fixed $k$ the first row gives FPT in $a$ on subcubic PM graphs. The planar bound allows unbounded degree. Outerplanar graphs have $w\le2$.

**Sparse restrictions**

| Setting | Decision | Result |
| --- | --- | --- |
| All four sparse restrictions | Prescribed exposed pair, fixed $k\ge3$ | NP-complete |
| Same sparse restrictions | Unrestricted $R>k$, fixed $k\ge5$ | NP-complete |
| 2-degenerate, hence also hardness for arboricity at most two or $K_{3,3}$-free | Unrestricted $R>4$ | NP-complete, [addendum §3](sparse_addendum.md#3-hardness-at-four-with-degeneracy-two) |
| $C_4$-free, also with 2-degeneracy | Unrestricted $R>4$ | **OPEN here** |
| Any or all four restrictions | Unrestricted $R>3$ | **OPEN here** |
| Merely $m=O(N)$, PM bipartite | $R>k$, fixed $k\ge3$ | NP-complete by padding |

The tables record proved results and identify open cases within the scope of this report. We make no priority claim. The complement of $2P_2$ is $C_4$, so the corresponding assertion about induced copies follows by complementation.

This report continues [the baseline note](../matching_note.md). The [149 Lean 4 theorems](../lean/README_FRONTIERS.md) cover the surplus construction, repair labels and several sparse graph bounds. The text gives the complexity arguments and running times. The [computational checks](#6-reproduction-and-evidence) test finite instances. The [literature notes](literature.md) distinguish earlier work from the results here.

### Exact size and certificates

To replace the size inequality by an equality, we must be able to enlarge a matching without losing its cost guarantee.

**Lemma (interpolation).** Let $G$ be a finite simple graph with matching number $\nu$, and let $k\ge1$ and $0\le a\le\nu$ be integers. If a matching of size at most $\nu-a$ has no augmenting path with at most $k$ new edges, one of size exactly $\nu-a$ has the same property.

**Proof.** Flip a shortest augmenting path of a nonmaximum matching $M$ to obtain $M'$. If $M'$ is maximum, its cost is infinite. Otherwise flip a shortest augmentation again to obtain $M''$. The net gain of two forces at least two disjoint $M$-augmenting paths in $M\triangle M''$. Their new edges all occur among the edges added by the flips, so

$$
2\ell(M)\le \lvert M''\setminus M\rvert\le \ell(M)+\ell(M').
$$

Thus $\ell(M')\ge\ell(M)$. Iteration to the prescribed size proves the lemma. The budget test always succeeds at $a=0$ and fails at $a>\nu$.

**Check a certificate.** Direct every bipartite edge from row to column and allow each matched edge also in reverse. A shortest walk between free ends is simple. Using a matched edge forward would force an immediate reversal, so the walk is an augmentation. We count forward edges and may exchange the shores without changing costs.

For general graphs we test simple paths explicitly. A walk that revisits a vertex can give a wrong answer in the presence of a blossom.

## 2. The sharp surplus boundary

A surplus lower bound $r$ means $\lvert N(S)\rvert\ge\min(n,\lvert S\rvert+r)$ for every nonempty set of rows. Equivalently, every nonempty empty rectangle $S\times T$ (both sides nonempty, no edges across) satisfies $\lvert S\rvert+\lvert T\rvert\le n-r$. Take $T$ to be all missed columns for the converse. This proves symmetry and, by Hall after endpoint deletion, extendability of every matching of size at most $r$. By **exact surplus** we mean the largest such $r$ in $[0,n-1]$.

**Count failed rounds.** Let $S_0=\{x\}$ for a near-perfect matching with free row $x$. In the four-vertex path from the Foreword, row 1 reaches column 2 and then its mate 3. Adding edge $14$ reaches the free column in the first round.

In general, on a failed round put $S_{i+1}=\{x\}\cup M^{-1}(N(S_i))$, where $M^{-1}$ takes columns to their matched rows. These are cumulative sets. Each unsuccessful round adds at least $r+1$ rows. Thus $k$ failures require $n\ge1+k(r+1)$.

Solving for $r$ gives the necessary bound $r\le r_{\max}$ in §1. At $n=ks+1$ and $r=s-1$ every inequality in this iteration is an equality. More generally let $n=ks+1+e$ with $e\ge0$ and the same surplus bound. After $k$ failures the row count for $0\le i\le k$ and the neighborhood count for $0\le i<k$ satisfy

$$
\begin{aligned}
1+is&\le \lvert S_i\rvert\le1+is+e,\\
(i+1)s&\le \lvert N(S_i)\rvert\le(i+1)s+e.
\end{aligned}
\tag{1}
$$

The upper bounds reserve $s$ for each remaining round. Applying the first neighborhood bound on each shore shows that each free end has degree at most $s+e$.

### 2.1 What the old construction already gives

The construction in the baseline note uses a matrix of side $h$, certifies $r=s-1$ and has side size $n=2h+ks$. Its gaps are

$$
\begin{aligned}
\lfloor n/k\rfloor-r&=1+\lfloor2h/k\rfloor,\\
r_{\max}-r&=\lfloor(2h-1)/k\rfloor.
\end{aligned}
$$

For integer $C\ge1$ use $s=\max(2,h^C)$. Then $n=\Theta_k(h^C)$ and both gaps are $\Theta_k(n^{1/C})$ asymptotically for fixed $C$. For any fixed $\varepsilon>0$ choose $C\ge\max(1,\lceil1/\varepsilon\rceil)$. The explicit graph has $O_k(h^{2C})$ construction time and space in an adjacency matrix. For a fixed power this calculation alone does not give a constant or logarithmic gap. The following construction removes the gap.

### 2.2 A weighted implication system

**Theorem 1 (exact surplus).** Fix integers $k\ge3$ and $e\ge0$. On connected balanced bipartite graphs with a PM, side size $n=ks+1+e$ for a positive integer $s$, and exact surplus $s-1$, it is NP-complete to decide whether some matching of size $n-1$ needs more than $k$ new edges to augment.

In the reduction the maximum such cost $R$ is $k$ on NO inputs and $k+1$ on YES inputs. Every matching of size $n-1$ with cost above $k$ exposes the same specified pair.

**Proof plan.** Build a relation in which a set of $s$ labels can have a small image only by encoding an all-ones square. Force the alternating search to visit such a set. For the converse, complete a matching from the square and count the rounds to the free column.

Start with an $h\times h$ binary matrix $A$ and $1\le p\le h$. We ask for a $p$ by $p$ all-ones square on arbitrary row and column sets, the balanced biclique problem. Set

$$
\begin{aligned}
b&=e+1, & w&=h+1,\\
s&=bh(w+1), & t&=b(pw+h-p).
\end{aligned}
$$

In particular $0<t<s$ and $t,s-t\ge b$. Use a label set $V$ of size $2s+e$. Its first $s$ labels form disjoint groups $U_i$ of size $bw$ and $Z_j$ of size $b$ for $1\le i,j\le h$. Add groups $D$ of size $s-t$ and $H$ of size $t+e$.

Use one row and one column copy of every label. The following list gives the entire core edge set, written as a relation $F$ from labels to labels.

* Put a complete square on every $U_i$ and $Z_j$.
* Put all edges from $V$ to $D$ and from $H$ to $V$.
* Put $U_i\times Z_j$ in $F$ exactly when $A_{ij}=0$.

Every label has its diagonal edge. For a row set $T$ let $F(T)$ denote its column neighbors, identified by label. For $p$-element index sets $I,J$ put

$$
T_{I,J}=D\cup\bigcup_{i\in I}U_i\cup\bigcup_{j\notin J} Z_j.
$$

Call a pair of $p$-sets $I,J$ a solution if $A_{ij}=1$ throughout $I\times J$. For every $T\subseteq V$ of size $s$ we claim

$$
\begin{aligned}
& \lvert F(T)\rvert\le s+e\\
&\iff T=T_{I,J}\text{ for a solution }I,J.
\end{aligned}
\tag{2}
$$

**Force whole groups.** A row of $H$ would reach all of $V$. Without it, $F(T)$ is a union of whole groups of sizes divisible by $b$, contains $T$ by the diagonal, and has size below $s+b$. It must equal $T$. In particular $D\subseteq T$.

**Count the groups.** If $i'$ upper groups $U_i$ and $j'$ lower groups $Z_j$ occur then $i'w+j'=pw+h-p$. Since $0\le j'\le h<w$, the unique solution is $i'=p,j'=h-p$. No zero of $A$ can run from a selected upper group to an omitted lower group.

Conversely these group choices are closed whenever $I\times J$ consists of ones. This proves (2), including partial selections inside a group. At zero slack it is the diagonal and equality alone that enforce closure.

### 2.3 The graph and all Hall inequalities

Let $d=k-3$. Add $s$ rows $P$, $s$ columns $Q$, a row $x$ and a column $y$. Write $X_0=\{x\}$ and for $1\le i\le d$ add $s$ rows $X_i$ and $s$ columns $C_i$ per index. Beyond $F$ put exactly the following edges.

* Each group $X_i$ sees $C_j$ for $1\le j\le\min(i+1,d)$. Also $X_d$ sees $Q$.
* Core rows see all $C_j$ and $Q$.
* Rows of $P$ see all columns. Only $P$ sees $y$.

Each described incidence is complete. For $d=0$, $x$ just sees $Q$. The side size is $ks+1+e$. Fix any nonempty row set $S$.

1. If $S$ meets $P$, its neighborhood contains every column.
2. With only $X$ rows, take the largest index $i$ present. The size is at most $1+is$ and the neighborhood has exactly $(i+1)s$ columns, including $Q$ if $i=d$.
3. Otherwise, with $P$ absent, let $u$ be the number of core rows present. There are at most $1+ds+u$ rows in $S$. It sees every $C_j$, all $Q$, and at least $u$ distinct core columns by the diagonal. Hence $\lvert N(S)\rvert\ge ds+s+u\ge \lvert S\rvert+s-1$.

These cases exhaust even sets straddling several layers and partial blocks. A singleton $x$ certifies exactness. Hall gives a PM. The graph is connected since $P$ sees every column and no row is isolated.

### 2.4 Soundness for every exposed pair

**Identify the free ends.** Suppose a matching of size $n-1$ survives $k$ rounds. Both ends have degree at most $s+e$ by (1). Only $x$ and $y$ qualify. Every other $X$ row has at least $2s$ neighbors, every core row sees $Q$ and at least $\lvert D\rvert\ge b$ core columns, and $P$ is universal. On the other shore, each core column sees $P$ and $H$, while $C_j$ and $Q$ see at least $P$ and all core rows. All these degrees exceed $s+e$.

**Exhaust the prefix.** By round $d$ no core row can have been reached. Its neighborhood would already include $ds+s+b$ columns, exceeding the bound $(d+1)s+e$ on $N(S_d)$. A row of $P$ would reach $y$ next round. Therefore $S_d$ consists of $X$ rows only and its lower bound $1+ds$ exhausts them. Their union of neighbors is exactly all $C_j$ and $Q$.

When $d>0$, $N(S_{d-1})$ contains no $Q$ since any reached $X_d$ would already see $ds+s>ds+e$ columns. Hence the $ds$ mates filling $S_d\setminus\{x\}$ use precisely the $C_j$. For $d=0$ this is vacuous.

**Recover the square.** The $s$ mates of $Q$ must therefore be core rows $T$, since a mate in $P$ reaches $y$ within $d+2$ steps. The neighborhood of $S_{d+1}$ contains all prefix columns, $Q$ and $F(T)$. By (1) at $d+1$ this gives $\lvert F(T)\rvert\le s+e$. Now (2) recovers the biclique. The argument imposed no ordering on the matching.

### 2.5 Lifting and the exact threshold

For any $p$-sets $I,J$ use the set $T$ on the right of (2), even if the square fails. Write $A_0=T\setminus D$ of size $t$, and $B_0$ for the remaining $s-t$ labels of the first $s$. Split $H=H_0\cup H_1$ of sizes $t,e$. The following are bijections from rows to columns, with diagonal matching in the last line.

| Rows | Columns |
|---|---|
| $X_i$ for $i\ge1$ | $C_i$ |
| $T$ | $Q$ |
| $P$ | $B_0\cup H_0$ |
| $H_0$ | $A_0$ |
| $B_0$ | $D$ |
| $H_1$ | $H_1$ |

**Read off the cost.** The two reservoir groups allow the residual matching even when $T$ is closed. The only free vertices are $x,y$. The first $d$ rounds reach exactly the successive $X$ prefixes by the incidence list and these bijections. Round $d+1$ adds $T$.

If the square fails, an edge to $B_0$ reaches $P$ in round $d+2$, and $y$ first appears in round $d+3=k$.

If the square succeeds then $F(T)=T$, so $P$ cannot be reached in round $d+2$. In round $d+2$ the columns $A_0$ reach $H_0$, which is nonempty and sees all core columns, reaching $P$ next round and $y$ one round later. The cost is $k+1$.

**Finish the reduction.** The global bound $R\le\lceil n/s\rceil=k+1$ follows since $e+1\le s$. Thus the two costs are exact. Alternating search checks a witness in polynomial time. The output has $O_k((e+1)h^2)$ vertices and quadratic construction time in that order. The promise itself can also be checked in polynomial time by the cuts in §6.

**Choose the residue.** Write $e=kd_0+j$ with $0\le j<k$. Then $r_{\max}-(s-1)=d_0$ and $n\equiv1+j\bmod k$. This realizes every fixed deficit and every residue. For $\lfloor n/k\rfloor-c$, take $e=k(c-1)$, or choose $j$ in the desired residue and $d_0=c-1-\mathbf1_{j=k-1}$.

At $c=1$ the divisible residue is forced NO, and every other residue permits wall hardness. Any weaker **lower bound** including a logarithmic or power deficit inherits wall hardness. This last implication does not assert exact equality for an arbitrary prescribed growing deficit. At $n\le k$ a PM alone forces NO and the formal $r_{\max}$ is negative.

**Exclude smaller matchings.** With $f\ge2$ free rows start simultaneously from them all. Each unsuccessful round gains at least $s-1+f$ rows. At $e=0$ this rules out $k$ failures for $f\ge2$ since $f+k(s-1+f)>ks+1$. For general $e$ the same exclusion follows on these instances by another argument. Two free rows include a row of degree $>s+e$, making the first gain $>s+e$ and subsequent gains at least $s$. Hence the hard instances also have $\beta_k$ equal to $n$ or $n-1$.

## 3. Bounded degree and a variable deficit

Use adjacency lists and unit-cost vertex indices. Write $D=2k-1$ and $q=\max(2,\Delta)$. A ball of radius $i$ has at most $B_i=\sum_{j=0}^i q^j$ vertices, even for $\Delta=0,1$. Use the empty ball and the bound zero for negative $i$.

Let $T(N,m)$ include linear setup and one maximum matching computation, for example $O((N+m)\sqrt{N+1})$ in bipartite graphs or $O((N+1)^3)$ with a cubic implementation of Edmonds' algorithm. An empty residual graph has a PM.

**Where the time goes.** For a fixed free set of size $f=\delta+2a$ let $p$ bound the number of vertices to saturate locally. Given $\nu$, one test takes

$$
O\big(q^p[T(N,m)+(p+1)^2+fkB_D]\big).
$$

Enumerating $J$ admissible free sets yields (3). The bounded-support search replaces $J$ by the cost of searching two bounded regions in (4). For bipartite PM graphs [§4](#4-localization-by-a-perfect-matching) gives separate bounds for column search and for a supplied nice tree decomposition.

### 3.1 Exposed sets and completion

**Theorem 2 (specified free set).** Given a finite simple graph of maximum degree $\Delta$, a vertex set $F$ and an integer $k\ge1$, it is fixed-parameter tractable in $\lvert F\rvert+k+\Delta$ to decide whether a matching exposes exactly $F$ and admits no augmentation with at most $k$ new edges.

**Proof.** Guess only the matched steps that a short augmentation could use. Once those choices exclude short paths, any perfect matching of the remaining vertices completes the witness.

**Bipartite window.** In a bipartite graph with shores $L,R$ start from the free rows $X$ and let $Y$ be the free columns. Reject if the remaining shore sizes differ. If a single pair $x,y$ has distance greater than $D$, including infinite distance, test for a PM of $G-\{x,y\}$. For a single pair within distance $D$, enumerate matchings covering

$$
R_0=(R\cap B_G(x,2k-3))\setminus\{y\},
$$

using one incident edge per such column and no other edges. Forbid $x,y$ and repeated mates. All selected rows belong to $B_G(x,2k-2)\setminus\{x\}$.

On a short augmentation every matched step starts at an odd position $1,3,\ldots,2k-3$ measured in edges from $x$, and ends one step later. The location claim applies to the matched steps, including when the path is shorter than $D$.

For multiple pairs replace the ball by the union over $X$ and remove all $Y$.

**Test completion.** Given the partial matching $M_0$, search only from $X$ to $Y$, using forward graph edges and backward edges in $M_0$. Reject if a walk costs at most $k$. Otherwise require a PM of $G-F-V(M_0)$. Any complete witness restricts to one such branch. Conversely every short path in any completion uses only the prescribed backward edges. A walk found in the partial search is still a directed walk in the completion and hence certifies a short augmentation. Unassigned residual vertices must never be treated as exposed.

**General graphs.** In a general graph take $W=B_G(F,2k-3)\setminus F$ and recursively select an uncovered vertex in $W$, branching over edges to unused nonfree neighbors. A selected edge may cover two vertices of $W$. Stop when all are covered.

Test **simple** odd paths of length at most $D$ between distinct members of $F$ with even-numbered edges in $M_0$ (number the first edge 1). Their odd edges cannot be matched in a completion because each is incident to a free endpoint or an endpoint of a prescribed matched step. All matched steps of an actual short augmentation occur in this search, by the same positional bound. Test the residual PM by a general matching algorithm. No directed-walk simplification through blossoms is being assumed.

**Boundary cases.** At $k=1$ the enumerated set is empty and only free-free edges matter. At $k=2$ a bipartite search covers exactly the nonfree neighbors of the free rows and tests direct and three-edge paths. If $y$ lies inside the ball, its removal from the saturation requirement leaves it available as the target.

A free isolated vertex cannot be a path interior, an uncovered isolated vertex outside $F$ prevents completion, and a forced leaf edge either branches once or fails. With a PM, a pair in different connected components cannot leave a PM after deletion because the two component orders become odd. The distance shortcut still uses the completion test. The same proofs allow a disconnected input and positive deficiency.

### Cost of enumerating free sets

For $f=\delta+2a$, let $p=fB_{2k-3}$, or $p=\lvert X\rvert B_{2k-3}$ bipartite. For $J=\binom Nf$ possible free sets, the total running time is

$$
\begin{aligned}
&O\big(T(N,m)+Jq^p A\big),\\
&A=T(N,m)+(p+1)^2+fkB_D.
\end{aligned}
\tag{3}
$$

Handle trivial parameter cases first. The search has at most $q^p$ leaves and depth $p$. Marking the current recursion stack gives path enumeration cost $O(fkB_D)$ from $f$ roots. In bipartite graphs one can take

$$
J=\binom{\lvert L\rvert}{\lvert L\rvert-\nu+a}\binom{\lvert R\rvert}{\lvert R\rvert-\nu+a}.
$$

This is XP in $a+\delta$ for fixed degree and $k$, and FPT in $\Delta+k$ for fixed $a,\delta$. It also gives the $n^2$ bound on pairs in the balanced case. Section 4 removes the quadratic number of matching tests entirely.

### 3.2 FPT with the deficit as parameter

**Theorem 3 (variable deficit).** Let $G$ be a finite simple graph on $N$ vertices with maximum degree $\Delta$, matching number $\nu$ and deficiency $\delta=N-2\nu$. For integers $a\ge0$ and $k\ge1$, deciding whether some matching of size at most $\nu-a$ resists all augmentations with at most $k$ new edges is FPT in $a+\delta+k+\Delta$.

With a supplied maximum matching the dependence on $N$ outside the parameter function can be linear. In particular the subcubic bipartite PM question for $k=1$ is FPT in $a$.

Fix a maximum matching $P$. For $a\ge1$ put

$$
\begin{aligned}
b&=B_D, & f&=\delta+2a,\\
h&=2a(fb+1), & H&=(\delta b+1)h,\\
S&=2H(f+fb), & R_0&=DS.
\end{aligned}
$$

We first prove that a YES instance has a witness changing $P$ on at most $S$ vertices. The support of a change is the set of endpoints of symmetric-difference edges. Start with a witness $M$ of size $\nu-a$ by interpolation. The nontrivial components of $P\triangle M$ are alternating paths and cycles.

**Long component.** If a component has at least $H$ edges of $P$, list those edges in traversal order, cutting a cycle between consecutive $P$-edges in the cyclic list. Delete from this list the edges meeting $B_G(V\setminus V(P),D)$. At most $\delta b$ edges are deleted. There is a contiguous surviving run of length $h$, since otherwise the original list would have length at most $(\delta b+1)(h-1)+\delta b=H-1$.

Inside such a run take $2a$ successive blocks of $fb+1$ edges. Choose one $P$-edge in each block so both its endpoints are at distance greater than $D$ from the $\delta$ original free vertices and the previously designated endpoints below. At a choice there are fewer than or equal to $f$ forbidden centers. Their balls meet at most $fb$ edges of $P$ because $P$ is a matching.

**Choose the new free vertices.** For odd blocks designate the first endpoint of the chosen edge in traversal order, for even blocks the last. Pair successive choices (1,2), (3,4), and so on. On each intervening segment including the two chosen edges replace its $P$-edges by the intervening non-$P$ edges. These segments are vertex-disjoint, start and end in $P$, and lie within the listed $h$ edges and their intervening edges. They lose one edge each and expose exactly the designated endpoints in addition to the original free vertices. Every pair involving a new free vertex is too far for a short augmentation.

All changed vertices lie outside the balls of the old free vertices, by the contiguous run choice. A short path between old ends would therefore be unchanged from $P$, which has none. This last precaution matters at positive deficiency. The support has at most $2h$ vertices.

**Short components.** Otherwise every component contains fewer than $H$ edges of $P$ and has at most $2H$ vertices. There are at most $f$ path components, since each has two endpoints free in at least one matching and $f\ge\delta$.

Restore $P$ on every cycle disjoint from the radius-$D$ balls of the free vertices of $M$. The free set is unchanged and all short augmentations would lie inside these balls, where nothing changed. At most $fb$ cycles remain. This proves the claimed bounded support with constant $S$.

**Local changes.** Join two support vertices if their graph distance is at most $D$. Separate the change into the connected components of this auxiliary graph. No changed edge crosses components. Restricting to any one component and using $P$ elsewhere is a matching. Its loss relative to $P$ is nonnegative by maximal cardinality of $P$. It is $k$-maximal, since a path of length at most $D$ can touch at most one component. On that path all edge statuses and both endpoint free statuses agree either with the full witness or with $P$.

**Combine changes.** The same argument proves the converse composition rule. Independently valid changes at mutual distance greater than $D$ can be applied together, with additive losses. Zero-loss components may be discarded. Each remaining component is contained in the radius-$R_0$ ball of any one of its vertices.

**Pack changes greedily.** Enumerate all positive-loss, individually $k$-maximal changes of support size at most $S$ contained in a ball of radius $R_0$ about each vertex. To enumerate inside a set, keep the edges of $P$ crossing its boundary fixed, reserve their inner endpoints, and enumerate all matchings on the remaining inner vertices.

Greedily retain a change whenever its support is farther than $D$ from all previously retained supports. Stop with YES if the accumulated loss reaches $a$.

**Recover a missed witness.** Otherwise after exhaustion there are fewer than $a$ retained supports with union $Z$. Every positive component of a small witness must meet $B_G(Z,D)$ by maximality of the greedy family. Hence after dropping zero-loss components that entire witness change lies in $B_G(Z,D+R_0)$. Enumerate all changes inside this last region, testing for validity and loss at least $a$. This final exhaustive step proves completeness even when the greedy choices were poor.

### Cost of the bounded-support search

For explicit bounds set $M_1=B_{R_0}$, $M_2=(a-1)S B_{D+R_0}$, $C(u)=(u+1)^2(q+1)^{u+2}(k+1) B_{2D+1}^2$. A bound is

$$
\begin{aligned}
O\big(&T(N,m)+N C(M_1)+C(M_2)\\
      &{}+N(aS+1)B_{D+1}\big).
\end{aligned}
\tag{4}
$$

Indeed enumeration makes at most $q+1$ choices per vertex including leaving it unmatched. Only paths touching the change need checking. Enumerate starting vertices within distance $D$ of the support and paths of length at most $D$ from these, looking up the changed mates locally. The same local lists and marked balls suffice to maintain the greedy exclusions.

The bound uses no assumption on the number of maximum matchings. It does not establish FPT in $a$ for arbitrary unbounded deficiency.

## 4. Localization by a perfect matching

**Theorem 4 (closed part).** Let $G$ be a finite balanced bipartite graph, let $k\ge1$ be an integer and let $P$ be any perfect matching of $G$, with its edges indexed $(l_i,r_i)$. Form the digraph $D_P$ with arc $i\to j$ exactly when $l_ir_j$ is an edge. Loops may be ignored. For each candidate free column $r_j$ let $C$ be the indices reachable **from** $j$, including $j$, and let $G_C$ be the graph induced by both copies of $C$.

1. A near-perfect matching exposing $l_i,r_j$ exists precisely when $i\in C$.
2. For any such $i$, the possible shortest augmentation costs in new edges with those ends in $G_C$ and in $G$ are identical.
3. If some $i\in C$ has $\operatorname{dist}_G(r_j,l_i)>2k-1$, some matching exposing just those ends needs more than $k$ new edges to augment. Otherwise $G_C$ is contained in the radius-$2k$ ball of $r_j$ in $G$.

**Find the feasible rows.** A simple directed path from $j$ to $i$ gives a matching by matching each successive path row to the next column and retaining $P$ off the path. For $j=i$ delete the one pair. Conversely $P\triangle M$ has one path between the free ends and otherwise cycles. Starting that path at $r_j$ and traversing $P$ first gives the directed path in this orientation.

**Preserve cost.** All neighbors of rows in $C$ are columns of $C$ by closure. Exactly $\lvert C\rvert-1$ such rows are matched, filling all internal columns except $r_j$. Thus no matching edge crosses the boundary. Forward steps cannot leave and backward steps stay inside. Restriction preserves cost, as does extension by $P$ outside.

**Use undirected distance.** In the far case the matching from part 1 suffices, since a repair of cost at most $k$ has length at most $2k-1$. Otherwise every row is in the stated smaller ball and its $P$-mate is one further step at most. No intrinsic radius claim about $G_C$ is needed.

This handles disconnected graphs, including unreachable pairs. A long directed path alone need not be a witness, since there could be graph shortcuts. It is the undirected distance of the two specified ends that is tested. At most $n$ reachability searches and $n$ truncated graph searches suffice, costing $O(n(N+m))$ after one PM computation in general.

**Bounded-degree consequence.** Mark the radius-$(2k-1)$ ball first, then stop directed search upon visiting any index whose row is unmarked. Use timestamps to avoid clearing the whole graph per source. Otherwise the bound $\lvert C\rvert\le b$ holds with $b=B_{2k-1}$.

Try all internal near-perfect matchings with $r_j$ free by assigning each internal row either a neighbor or the free symbol. Reject repeated columns, or anything other than exactly one free row and exactly that free column. Alternating search checks the rest. A bound including setup is

$$
O\big(T(N,m)+n(q+1)^{b+1}(b+1)^2\big).
$$

This removes the need for any additional large matching calls. One may replace this crude enumeration by §3.1 inside $G_C$.

### A tree decomposition algorithm with explicit states

To decide survival on a small-width graph, we need constraints that can be checked one edge at a time.

**Lemma (repair labels).** Let $M$ be a matching in a finite bipartite graph and let $k\ge1$ be an integer. Every augmentation of $M$ needs more than $k$ new edges if and only if the following labeling exists.

Assign each row a label in $\{0,\ldots,k\}$ and each column a label in $\{1,\ldots,k+1\}$. On every edge $uv$ from row to column impose

$$
\lambda(v)\le\lambda(u)+1.
$$

A chosen matching edge also requires equality of its two labels. Free rows must have label 0 and free columns label $k+1$.

**Proof.** Along a directed augmentation the label rises by at most one per forward step, so reaching any free column costs at least $k+1$.

Conversely use the minimum forward costs from all free rows, with unreached distances infinite. Matched vertices of a pair have equal distances since the only entry into its row is from its matched column, and reversal is free. Cap these equal distances at $k$, keep each source at 0 and set each target to $k+1$. A neighbor of a target must have distance at least $k$, so all inequalities hold.

**Invariant.** Require exactly one free column, named or counted, and cover every other column. Balance then forces exactly one free row. A state represents all assignments satisfying the constraints on processed edges and forgotten vertices.

On a rooted nice tree decomposition maintain labels and one bit per bag vertex indicating whether a processed edge has matched it. Assign each graph edge to exactly one introduction node with both endpoints present.

**Transitions.** Start with the empty assignment. Initialize new bits to zero. At an edge check the inequality, and either skip it or select it if both bits are zero and labels equal, changing both bits to one. At a join require identical labels, disjoint sets of used vertices and take the bitwise union.

On forgetting a vertex, a zero bit requires its free label, and a one bit precludes that label. With a named column require exactly it to be free on its shore. Otherwise count free columns at forget nodes, adding counts at joins and discarding totals above one.

**Terminal condition.** Accept at the empty root with count one, or the named condition enforced. Induction on the processed edge sets proves that the states describe exactly the extendible partial assignments as far as processed constraints are concerned. Each forgotten vertex has all its incident edges processed, and joins have independent edge sets meeting only on their bag.

### Running time and the planar case

For width $w$ and $p'$ nice nodes a bound is $O(p'(w+1)^2[3(k+1)]^{w+1})$ using indexed tables. There are three disjoint bit assignments per vertex at a join.

Taking a decomposition of width at most $5w+4$ from the [single-exponential approximation](https://arxiv.org/abs/1304.6321) and standard bag subdivision gives $2^{O((w+1)\log(k+1))}N$ time. For example, replace high branching by binary joins and interpolate adjacent bags by forgetting then introducing their differences. Assign edges at a bag containing both endpoints using a scan of the bag pairs and integer sorting by endpoint indices. These operations cost polynomial factors in the width times the decomposition size plus $O(N+m)$.

For outerplanar graphs a triangulated outerplane block has a tree of triangles joined across diagonals, and bridge and articulation bags glue the blocks with width at most two. In fact the explicit program is polynomial even for input $k$ at fixed treewidth, since $k\ge n$ can immediately be rejected.

**Planar consequence.** For a fixed column apply Theorem 4. In the remaining case the induced radius-$2k$ ball in the full graph has radius at most $2k$ because shortest paths to its center stay in the ball. A planar graph of radius $r$ has treewidth at most $3r$ ([Dujmović, Morin and Wood, Theorem 15](https://arxiv.org/pdf/1306.1595#page=14)). Its subgraph $G_C$ thus has treewidth at most $6k$.

Run the preceding program on $G_C$ with the column named. This gives $2^{O(k\log(k+1))}N^2$ total time since $m=O(N)$ and there are $n$ choices. This proves tractability on planar graphs despite arbitrarily large hub degrees. The same reasoning applies to any class with an effective treewidth bound on radius-$2k$ balls, including bounded Euler genus by the cited theorem.

For a prescribed pair one cannot use unrelated far pairs as a YES certificate. Thus the localization proof for the unrestricted question makes no blanket claim about prescribed planar endpoints.

## 5. A sparse reduction and its limits

**Theorem 5 (sparse graphs).** Fix an integer $k\ge5$. On connected balanced bipartite graphs with a perfect matching, girth at least six and degeneracy at most two, it is NP-complete to decide whether a matching one edge short of perfect needs more than $k$ new edges to augment. With a prescribed free row and column the decision is NP-complete for each fixed $k\ge3$.

**Proof plan.** Encode truth and clause choices at the neighbors of two prescribed ends. Bound the repair cost at every other pair before adding paths that force the intended choices.

**Rectangle test.** For a near-perfect matching with free $x,y$ and $xy$ absent, let $T$ be the row mates of $N(x)$ and $U$ the column mates of $N(y)$. Then cost exceeds three exactly when $T\times U$ has no edge. An edge gives a walk of cost at most three, shortening to two if it is itself the matched middle edge. Conversely the middle edge of a length-three or length-five augmenting path belongs to this rectangle. Thus a separate exclusion of a matching edge between $N(x)$ and $N(y)$ is redundant.

### 5.1 Base graph

Use satisfiability with $v\ge1$ variables and $c\ge1$ nonempty clauses of at most three literals, without repeated variables in a clause. This restriction follows by removing tautologies and duplicate literals from 3-SAT and handling trivial constant instances separately.

Use $p=v+c$ pairs of ports, indexed by variables and clauses separately. There is a special row $x$, a special column $y$, columns $a_i$ and rows $b_i$ for each index $i$. Add the edges

$$
xa_i,\qquad b_i a_i,\qquad b_i y\qquad(1\le i\le p).
$$

* At a variable index $i$ give $a_i$ two ordinary row neighbors, for truth values 0 and 1. Give $b_i$ one ordinary dummy column neighbor.
* At a clause index $j$ give $b_j$ one ordinary column per literal occurrence. Give $a_j$ one ordinary dummy row neighbor.
* Each literal column has one conflict edge to the truth row of its variable that makes this literal false. There are no other direct ordinary edges.

All groups introduced here are disjoint. Add ordinary filler vertices on the smaller ordinary shore to make the ordinary sets $W$ (rows) and $Z$ (columns) equally large, say of order $t$. For every **nonedge** $uv$ of $W\times Z$ make three internally disjoint private paths

$$
u-\alpha-\gamma-v,
$$

with a new column $\alpha$ and row $\gamma$ per copy. Their internal vertices have degree two. This completes the base. If $l$ is the number of literal occurrences, its side size is $1+p+t+3(t^2-l)$ and it has $3p+(2v+c)+(v+l)+l+9(t^2-l)$ edges. The edge count here uses $2v+c$ row options at the $a$ ports and $v+l$ column options at the $b$ ports.

**Class checks.** The ordinary vertices are connected since every opposite pair is linked directly or by a path. Each port has an ordinary neighbor. This proves connectivity including all internal vertices and both special ends.

**Exclude four-cycles.** No four-cycle can use a private path, since the degree-two interior would force the whole path and a direct edge between its ends. In the remaining graph two distinct $b$ rows share only $y$, and $x$ shares only $a_i$ with $b_i$ and at most one port with an ordinary row.

Two ordinary rows can share at most one port and cannot share a literal, since each literal has one conflict. An ordinary row and $b_i$ can share at most one literal because a variable occurs at most once in a clause. Sharing the port $a_i$ as well would require a conflict at the same index, whereas every conflict joins a variable index to a different clause index. Dummy columns have no conflicts. This exhausts all row pairs.

**Bound degeneracy.** Remove the path interiors first, then literal, dummy and filler columns, each now of degree at most two. Remove ordinary rows, now of degree at most one. The ports now have degree at most two and the remaining special ends are isolated after their removal. Thus every subgraph has a vertex of degree at most two. In particular no $K_{3,3}$ occurs.

Orient edges forward in this removal order and assign the at most two outgoing edges distinct colors. Each color is a forest since the earliest vertex of any monochromatic cycle would have two outgoing edges of that color. This proves arboricity at most two.

**Prescribed pair.** If $x,y$ are exposed and the cost exceeds three, no $b_i a_i$ is matched, by the two-step repair. Hence all $a_i,b_i$ select ordinary neighbors. The truth rows selected by the variable ports define an assignment. Every clause selects a literal whose conflict row was not selected by the rectangle test. Thus all clauses hold.

Conversely select the truth rows of a satisfying assignment, a true occurrence per clause and all dummy choices at the corresponding ports. Match these choices to the ports. The unused ordinary shores have equal size $t-p$. Pair them by any bijection. Use a direct edge if available and otherwise match the two outer edges of one private path for that pair. On every unused path match its middle edge. This leaves just $x,y$, and the rectangle contains no conflict.

Even for an unsatisfiable formula arbitrary legal port choices give a near-perfect matching by this construction. From any selected ordinary row to any selected ordinary column there is a direct edge or an unused path with matched middle edge. Consequently the constructed matching has an augmentation costing at most four. Flipping gives a PM in either case.

**Why the graph is nonplanar in general.** Contracting paths (using just one copy per missing ordinary edge) gives a $K_{t,t}$ minor on the ordinary vertices after other vertices are removed. Here $t\ge3$ for the stated inputs. This obstruction is independent of any planar layout of the formula.

### 5.2 Controlling arbitrary exposed vertices

We prove the following bounds on the base for **every** near-perfect matching.

| Free pair | Upper bound on cost |
|---|---|
| $x,y$ | 4, and at most 3 on an unsatisfiable formula |
| Exactly one of the special ends | 4 |
| Neither special end | 5 |

**Cross the ordinary sets.** Any ordinary row can reach any ordinary column in at most two forward edges. In the nonedge case a copy whose middle is unmatched either uses $u\alpha$, uses $\gamma v$, or has both its internal vertices free. At most two copies use the outer endpoints. If a copy has both internal vertices free, the matching has a cost-one repair there and we are already done. Otherwise a third copy has its middle matched. In what follows assume away such a cost-one repair.

A free internal row can reach an ordinary row in one forward step by its internal column (which must be matched to $u$). Dually an ordinary column reaches a free internal column with one forward step after reversing to the internal row matched to that ordinary column. A free ordinary vertex requires zero such steps. These walk segments may be concatenated, since a directed walk between free ends suffices.

**One or both special ends free.** When $x$ is free, a free $a_i$ is immediate. Otherwise all $a_i$ are matched. If $y$ is matched to $b_j$, the mate of $a_j$ must be ordinary. If $y$ is free, either some $a_i b_i$ gives a two-step repair or all ports have ordinary mates on both shores. This proves the first two rows of the table by the ordinary-to-ordinary bound and symmetry (a free $b_i$ next to $y$ is immediate).

**Two free ports.** Suppose neither special end is free. For a free $b_i$ and a free $a_j$, equality $i=j$ gives an edge. Otherwise $a_i$ is matched to $x$ or to an ordinary row. In the first case $b_i$ reaches $a_j$ in two steps via $x$. Dually if $b_j$ is matched to $y$ the repair takes two steps. In all other cases both ends are within one step of the ordinary sets, giving cost at most four.

**One or no free ports.** For a free $b_i$ and a free ordinary or internal column, every $a$ is matched. If $a_i$ has an ordinary mate we have the same bound. If it is matched to $x$, let $b_j$ be the mate of $y$. Then $j\ne i$, and $a_j$ must be matched to an ordinary row. The walk through $a_i,x,a_j$ reaches that row at cost two. The total is at most $2+2+1=5$. Swapping the shores proves the remaining port case. With no exposed port the bound is $1+2+1=4$. This proves the table.

Pairing $b_i$ with $a_i$ by an available edge is useful in this proof even though a successful prescribed-pair witness cannot match such an edge.

### 5.3 Two paths for the unrestricted problem

Attach a fresh pendant path of $2d$ edges to $x$, and one of $2f$ edges to $y$, where $d=k-4$, $f=1$ for $k\ge5$. These are bridges. They preserve the class restrictions, balance and the PM (pair the new vertices successively). For the prescribed-pair version at any $k\ge3$ take $d=k-3$, $f=0$ and name the outer tips, interpreting a zero-length path as its root.

**Project to the base.** Number each path from its root at 0. A free vertex at odd position on either path could walk outward, starting with its next edge. The next vertex is free or matched farther out, so this gives an augmentation of cost at most the half-length. Such a free vertex is impossible at cost above $k$. Every odd position is therefore matched along the path.

Removing both paths' new vertices costs exactly $d+f$ matching edges, leaving a near-perfect base matching. If a root is covered in the base all its new vertices are matched. If it is free there, exactly one even position, possibly the root, is exposed along that path.

**Lift an augmentation.** From position $2i$ the matching toward the root is forced on the pairs $(0,1),(2,3),\ldots,(2i-2,2i-1)$, by counting or working inward from the hole. Any base augmentation therefore lifts with extra cost at most $d$ for a free base $x$ and $f$ for a free base $y$, and zero for any other end.

**Unsatisfiable formulas.** On a NO input the four possibilities give upper bounds $3+d+f$, $4+d$, $4+f$, and $5$, all at most $k$ in the unrestricted construction.

**Satisfiable formulas.** On a YES input lift the prescribed solution with both outer tips exposed. A simple augmentation must traverse both pendant portions, so its cost is exactly the base cost plus $d+f$, namely $k+1$. When the tips are prescribed the same exact shift applies in both directions, also for $k=3,4$. This proves Theorem 5.

The construction is quadratic in the size of the formula plus $O(k)$, and verification uses alternating search.

### 5.4 Failed reductions and scope

**Counterexamples at three and four.** For the contradictory formula $(X)\land(\neg X)$ the base has 50 vertices per side. The first matching below exposes internal row `r3` and $y$ at cost 4. With just one two-edge path at $x$ the second exposes the new tip `sx0` and internal column `c41` at cost 5.

Use the naming convention of [the constructor](verify_sparse.py). Include all middle pairs `rI cI` for $0\le I<42$ except the listed indices, then add the edges shown. The [sparse log](verify_sparse.log) records both matchings in full.

~~~text
k=3   omit 3,21,41
x a0    b0 v0    b1 a1    b2 a2    t0.1 l2.0    t0.0 c3
u1 c21  r21 l1.0   u2 c41  r41 z0

k=4   omit 5,35,41
x px0   t0.1 a0   b0 v0   b1 y   u1 a1   b2 a2
t0.0 c5   r5 l2.0   u2 c35   r35 l1.0   r41 z0
~~~

**A systematic obstruction.** In fact the base is *always* YES at three, even for an unsatisfiable formula. Fix a clause index $j$, an occurrence column $v$ in that clause, and the truth row $u$ making that occurrence true. Choose a private path $u-\alpha-\gamma-v$, which exists because $uv$ is absent. Expose $x,\alpha$. Match $\gamma$ to $v$, $b_j$ to $y$, the dummy row at $j$ to $a_j$, and every other $b_i$ to $a_i$.

Pair $u$ to a variable dummy column via another private path, using its outer edges. Complete the remaining ordinary pairs by any bijection as before and use all remaining unused middle edges. This is possible because the one removed dummy row balances $v$, and the special path with free $\alpha$ uses only $v$ among ordinary ends.

The row mates of $N(x)$ are the dummy row at $j$ and all $b_i$ except $b_j$. The column mates of $N(\alpha)$ are $v$ and the private column matched to $u$. Neither has a neighbor among those row mates. Thus the cost exceeds three and is exactly four by the table. Moving the free row to the tip of one two-edge path at $x$ gives cost five on every input, defeating that attempted unrestricted reduction at four as well.

Spending a step at **each** end separates these cases at $k=5$. This obstruction concerns this construction alone. The [addendum](sparse_addendum.md) resolves four when four-cycles are allowed. The planar argument does not settle three or four on the simultaneous class, since every ordinary pair on opposite shores has graph distance at most three, so a ball of constant radius contains a subdivision of $K_{t,t}$.

**Padding for a global edge bound.** For the weaker promise $m=O(N)$ without hereditary restrictions, add as many disjoint isolated edges as the original number of edges to a hard baseline instance. A size-one-deficit matching uses a PM on every component but one, and an omitted isolated edge costs one. Thus for $k\ge1$ the answer is unchanged. This gives no bounded-arboricity conclusion.

## 6. Reproduction and evidence

Run in this directory with CPython 3.12.13. The local dependency and cache directories are ignored. The tests need no network access once dependencies are installed. Run without Python optimization so assertions are enabled. The following PowerShell commands regenerate the mathematical logs.

~~~powershell
uv --cache-dir .cache pip install --target .deps --python 3.12 -r requirements.txt
python3.12 -B -u verify_wall.py | Tee-Object -FilePath verify_wall.log
python3.12 -B -u verify_bounded_degree.py | Tee-Object -FilePath verify_bounded_degree.log
python3.12 -B -u verify_sparse.py | Tee-Object -FilePath verify_sparse.log
python3.12 -B -u verify_extra.py | Tee-Object -FilePath wall.log
python3.12 -B -u verify_obstruction.py | Tee-Object -FilePath verify_obstruction.log
~~~

The pinned versions are in [requirements.txt](requirements.txt). The auxiliary log named [wall.log](wall.log) contains additional tests of all three tracks. The metadata searches are documented separately in [literature.md](literature.md). Times, SAT models and metadata results may vary.

### Exact surplus and SAT semantics

For a concrete graph, fix a potentially missed column $j$ and let $W$ consist of its nonneighbors. For each forced row $i\in W$ build a source-to-row network with capacity one to each row of $W$ except a prohibitive capacity to $i$. Send prohibitive capacity along graph edges from these rows and unit capacity from each column to the sink. With prohibitive capacity $3n+1$, the minimum cut is

$$
\lvert W\rvert+\min_{i\in S\subseteq W}\big(\lvert N(S)\rvert-\lvert S\rvert\big).
$$

Indeed a finite competitive cut must contain $i$ and all neighbors of source-side rows on its source side, and the cheapest cut for those rows has exactly their neighbors there. A cut using every row and its neighbors costs at most $n$.

Taking the minimum over the anchors covers **all** nonempty sets missing a column. If none exist the surplus is $n-1$. Identical exclusion sets and identical forced-row neighborhoods can be merged by symmetry. The checker also uses literal all-subset enumeration for the smallest sizes. It never substitutes sampled Hall tests.

The encoding in [`common.py`](common.py) uses an edge variable per possible matched pair, an unmatched flag per vertex and exactly-one constraints at each vertex and on each shore's flags. Chosen edges imply their availability literals. From the exposed row flag propagate along every available edge, then back on chosen matching edges. Forbid a reached free column in each of $k$ layers.

Only forward implications are needed. Every actual walk is forced into the encoding, and choosing exactly the reachable sets extends any valid matching to a model. Both free flags remain variables in the unrestricted runs. Every SAT model is decoded and independently checked by alternating BFS. Negative answers come from solver runs, without exported proof certificates.

### Surplus instances and controls

The script [`verify_wall.py`](verify_wall.py) and [its log](verify_wall.log) check 76 concrete graphs with PM and exact surplus using 2,540 anchored cuts, six also by all subsets, and 172 direct lifts with exact costs.

The SAT matrix bits are free. For each $p$-square one disjunction requires a zero in NO runs. The wrong-pair query excludes only simultaneous exposure of $x,y$. The largest slack test adds redundant propagation for the mates of the two neighborhoods, with lower bounds from constant edges and the empty rectangle constraint. It fixes neither the input nor the exposed pair. The raw smaller tests use no rectangle or surplus lemma.

CaDiCaL 1.9.5 and Glucose 4 agree in all 21 runs, including both targets at $h=2$.

**Negative control.** The deliberately broken construction suppresses the implications. At $h=p=1,k=3,e=0,A=[0]$ the solver recovers $x,y$ with cost four, matching $0,1,3$ to $Q_2,Q_0,Q_1$, $P_0,P_1,P_2$ to $5,2,4$, and $2,4,5$ to $3,0,1$. The omitted zero constraint is exactly the missing obstruction. A weaker cost threshold on a NO instance and legal positive instances are SAT.

### Bounded-degree enumeration

The script [`verify_bounded_degree.py`](verify_bounded_degree.py) and [its log](verify_bounded_degree.log) compare [the algorithms](local.py) against **all** matchings on each tested graph. The oracle enumerates simple paths of lengths 1, 3, 5, 7 before looking at matchings and tests the required interior edges.

There are 531 labeled balanced bipartite inputs through side size three, all 843 labeled nonempty-order subcubic general graphs through order five, 2,100 random PM bipartite inputs including 700 cubic, 320 random general inputs and 27 structured paths and circulants. These counts are trials and allow repeated isomorphism types.

The runs score 1,537,442 matchings, check 422,964 free sets, 9,532 PM decisions, 12,104 packing comparisons and 1,120 tree-program decisions. The near-target cases include 65,440 nonedges.

The suite includes 1,176 disconnected trials, 611 with isolates, and 122 using blossom completion instead of cached recursive PM checks. At small sizes the parameter bounds often cover the entire graph. These runs establish no empirical scaling claim.

### Sparse and planar checks

The script [`verify_sparse.py`](verify_sparse.py) and [its log](verify_sparse.log) check the class promises, including connectivity, bipartiteness, PM, girth, maximum degree, core number and NetworkX planarity. The reduction instances are nonplanar as predicted.

Symbolic runs fix the clause-variable incidence pattern and freely choose literal signs. To ask for unsatisfiability, for every possible assignment the solver must designate a clause whose literals are all false. For constant graph size across choices, a private path replaced by a direct conflict leaves its middle pair isolated as a separate matching edge. It cannot support a witness above cost one, and compact examples are independently rebuilt.

The negative checks at five and six allow **both** exposed ends to vary. The unpaired test at five is just a small additional check, with no theorem inferred.

A separate seed generates 360 PM planar graphs checked with NetworkX, using checked embeddings, for 1,080 comparisons of the reachability and tree algorithm against unrestricted SAT. Six further planar fan and star trials test high degree. The code uses a heuristic to *find* a valid decomposition on small inputs, while the time bound in §4 uses the guaranteed approximation algorithm.

### Additional tests

The script [`verify_extra.py`](verify_extra.py) checks 54 long path and cycle configurations, including nonzero deficiency, and 14 disconnected packing decisions. It checks all four rows of the endpoint analysis (splitting the two one-end cases) on two symbolic incidence patterns. All eight searches for violations are UNSAT on both solvers. It also checks another fixed-pair negative, 1,404 arithmetic instances and 30 exact surplus and lift instances covering all residues for $k=3,4,5$.

The [systematic obstruction test](verify_obstruction.py) constructs the unintended witness directly for every sign pattern of three incidence templates, with and without the first pendant path. Its [log](verify_obstruction.log) records 104 unintended witnesses, 364 satisfying lifts and 292 unsatisfying lifts, all with the predicted exact costs. The computational evidence is finite. For the updated unrestricted cases and separate experiments, see the [sparse addendum](sparse_addendum.md).

### Correspondence with Lean 4

The [Frontiers guide](../lean/README_FRONTIERS.md) links the 149 theorems to their declarations. For positive $s$ the [layer bounds](../lean/Frontiers/WallCounts.lean#L36) allow any nonempty free row set. The [closure equivalence](../lean/Frontiers/WallClosure.lean#L161) is (2). With $k=d+3$, the [forced ends](../lean/Frontiers/WallGraph.lean#L143), [two outcomes](../lean/Frontiers/WallGraph.lean#L419) and [residue construction](../lean/Frontiers/WallGraph.lean#L448) give the combinatorial part of Theorem 1. The YES equality is written $\beta_k+1=n$.

For bipartite matchings with the same free sets, [local completion](../lean/Frontiers/SparseBounds.lean#L49) compares the windows in §3.1. Given a diagonal PM, [feasibility](../lean/Frontiers/ClosedPart.lean#L225) uses reachability from the free column. [Cost preservation](../lean/Frontiers/ClosedPart.lean#L301) allows any successor-closed set containing both ends. The [label equivalence](../lean/Frontiers/RepairLabels.lean#L74) requires positive $k$. The general-graph packing proof, complexity bounds and experimental checks are separate arguments.
