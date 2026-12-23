"""Second OpenAlex pass for alternate terminology and predecessor citations."""
from literature import *
q2=[dict(qs[9],page=2),cited('W2246364945'),cited('W2053303140'),cited('W2027960705'),
    title('Generalised maximal independence and clique numbers'),title('On generalised minimal domination parameters for paths'),
    title('On the algorithmic complexity of twelve covering and independence parameters')]
q2 += [query(z) for z in [
    '"(k-1,k)-replacement" AND "Manlove"', '"maximal matching" AND "Manlove" AND "minimum" AND "McRae"',
    '"minimum strongly maximal matching"', '"minimum 2-maximal"', '"minimum 3-maximal"', '"k-maximal independent sets" AND "bipartite"',
    '"generalised maximal independence" AND "line graph"', '"minimum k-maximal independent set"',
    '"equimatchability" AND "shortest augmenting"', '"strongly maximal matchings" AND "augmenting paths" AND "minimum"',
    '"every nonmaximum matching" AND "shortest augmenting"', '"every non-maximum matching" AND "shortest augmenting"',
    '"worst local optimum" AND "matching" AND "augmenting paths"', '"all local optima" AND "maximum matching" AND "augmenting path"',
    '"locality gap" AND "maximum cardinality matching" AND "augmenting paths"',
    '"augmenting path of length at most 5" AND "maximal matching" AND "NP-hard"',
    '"minimum maximal matching" AND "augmenting path" AND "length three"', '"minimum maximal matching" AND "local search" AND "augmenting"',
    '"minimum maximal matching" AND "pendant path"', '"minimum maximal matching" AND "subdivision graph"',
    '"well-covered" AND "k-maximal" AND "independent sets" AND "NP-complete"',
    '"k-maximal" AND "matching" AND "Mynhardt" AND "bipartite"',
    '"every k-maximal" AND "maximum" AND "matching" AND "graph"',
    '"k-maximal" AND "independent" AND "line graphs" AND "NP-hard" AND "matching"',
    '"2-maximal" AND "line graphs of bipartite graphs"',
    '"minimum saturating matching" AND "augmenting"',
    '"short augmenting paths" AND "near-perfect matchings" AND "bipartite graphs"',
    '"augmenting path" AND "near-perfect matching" AND "extendable" AND "shortest"',
    '"augmenting path" AND "every matching" AND "matching covered" AND "shortest" AND "bipartite"',
    '"augmenting paths" AND "bipartite" AND "shortest" AND "matching gap" AND "equimatchable"',
    '"local optima" AND "maximal matchings" AND "augmenting" AND "suboptimal"',
    '"minimum maximal matching" AND "approximation ratio" AND "short augmenting"',
    '"maximal independent" AND "Manlove" AND "generalized maximal independence"',
    '"largest shortest augmenting path"', '"length of the shortest augmenting path" AND "NP-complete" AND "near-perfect"',
    '"depth" AND "equimatchable" AND "local search" AND "matching"']]
if __name__=='__main__': screen(q2,'second_')
