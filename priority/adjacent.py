"""Follow the reachable-matching literature and alternative formulations."""
from literature import cited, query, screen
qs = [cited(w) for w in ['W4386083442','W2211879059','W4321438440']] + [query(q) for q in [
'"k-maximum matching" AND "augmenting paths" AND "maximum size"',
'"minimum k-maximum matching"',
'"minimum k-maximal matchings"',
'"minimum k-maximal independent sets"',
'"minimum cardinality" AND "k-maximal matching"',
'"(k-1,k)" AND "augmenting paths" AND "minimum maximal matching"',
'"maximal matching" AND "augmenting paths" AND "worst-case local"',
'"maximum length of a shortest augmenting path"',
'"maximum shortest augmenting path" AND "matching"',
'"shortest augmenting path" AND "all non-maximum matchings"',
'"shortest augmenting path" AND "arbitrary matching" AND "equimatchable"',
'"perfect matchings" AND "Hamming distance" AND "near-perfect matching" AND "NP-hard"',
'"k-maximal" AND "equimatchable" AND "matching"',
'"matching extendability" AND "shortest augmenting path"',
'"minimum maximal matching" AND "efficient domination" AND "subdivision graph"',
'"minimum maximal matching" AND "Kratochvil" AND "perfect code" AND "planar"',
'"2-maximal matching" AND "k-maximum matching"',
'"1-maximal matching" AND "local optimum" AND "3-maximal"'
]]
if __name__ == '__main__':
    screen(qs,'adjacent_')
