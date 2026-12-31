# Weighted Erdős–Ko–Rado properties for faces of 3-polytopes

Code and formal proofs for the paper *Weighted Erdős–Ko–Rado properties for faces of 3-polytopes*
by Narmandakh Garam and Bolortsetseg Tserendorj.

## code/ (Python)
Needs Python 3 and `pip install numpy scipy networkx mpmath`. Run a file with, for example,
`python code/switch_check.py`.

- `switch_check.py`: interval-arithmetic proof of the single switch on P(3,t,t)
- `uniform_check.py`: lists the intersecting families of the 18 Platonic and Archimedean solids
- `octahedron_check.py`: exact and interval-arithmetic check of the octahedron in Proposition 8.8
- `examples_check.py`: recomputes the numerical examples
- `scan_check.py`: floating-point counts for the rhombicuboctahedron and Remark 7.5, and the scan in Question 10.1

## lean/ (Lean 4)
A Lake project for Lean 4.34.0 and Mathlib v4.34.0. With Lean installed through elan:

    cd lean
    lake exe cache get
    lake build EKR.Main

The snub dodecahedron and the truncated icosidodecahedron need several minutes and up to 8 GB of
memory. `Main.lean` ends with `#print axioms` for the main results; the output should list only
`propext`, `Classical.choice` and `Quot.sound`.

Where to find each result, in `lean/EKR/`:

| Paper | File |
|---|---|
| Definition of realizations, centroid and weights | `Polytope` |
| Formula (1), the weights sum to 1 | `SolidAngle`, using `Girard` |
| Lemma 3.2, the optimal families in Propositions 3.3, 3.5, 3.7, 3.9 | `Solids`, `FrameWeights` |
| Proposition 4.1, counts in Example 3.12 | `General` |
| Proposition 4.2 | `SimplePolytopes` |
| Proposition 4.3, with optimal in place of maximal families in (1) and (2) | `General`, `Solids`, `FrameWeights`, `PrismExtra` |
| Proposition 4.4 | `Prism`, `PrismWeights` |
| Lemmas 5.1, 5.2, Proposition 5.3, Theorem 5.4, Proposition 5.6 | `AntiprismFamilies` |
| Corollary 5.5, Appendix A | `Antiprism` |
| Example 5.7, with its decimals | `Frustum` |
| Lemma 6.1 | `Heavier`, `RegularFace` |
| Table 1 | `UniformTable` |
| Theorem 6.2, the 18 solids, with S and M | `Checker`, `UniformData`, `UniformSmall`, `TruncatedIcosidodecahedron`, `SnubDodecahedron`, `Main` |
| The faces in Lemma 7.1, Lemma 7.2, Theorem 7.3 | `Octahedron`, `OctahedronWeights` |
| Proposition 7.4 | `Switch` |
| Decimals in Example 3.6 and after Proposition 7.4 | `Decimals`, using `Trig` |
| Theorem 8.1 | `ProjectiveMap`, `Stretch`, `Vertices`, `Realizations` |
| Lemmas 8.2 and 8.5 | `Centring` |
| Corollary 8.7 | `FrameWeights` |
| Proposition 8.8, with its decimals | `OctahedronFamilies` |
| Remark 8.9 (every dimension) | `AnyDimension` |
| Corollary 8.10 | `Triangular` |
| Theorem 8.11 | `HigherPartTwo` |

Not formalized: the comparison of weights in Remark 7.5 and the count 32 for the rhombicuboctahedron; that the third
column of Table 1 contains the types of all maximal families (`UniformTable` proves an entrywise bound,
which is enough for Theorem 6.2); that the symmetry groups of the
18 solids act transitively on the vertices; the classification of the uniform convex polyhedra, which the paper cites
([Coxeter, Longuet-Higgins and Miller 1954](https://doi.org/10.1098/rsta.1954.0003),
[Skilling 1975](https://doi.org/10.1098/rsta.1975.0022)), and the shapes of the regions in
Figure 6, which are numerical. The proof of Theorem 8.1 in `Realizations` takes a different route from
the paper and does not use Lemmas 8.2 and 8.5, which are proved separately in `Centring`.
What it needs of Lemmas 8.3 and 8.4 is proved inside `Stretch` and `Realizations`, not as separate
statements.
