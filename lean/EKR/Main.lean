/-
  The results in one place, and the axioms they use.
-/
import EKR.General
import EKR.Solids
import EKR.Heavier
import EKR.UniformTable
import EKR.Families
import EKR.ProjectiveMap
import EKR.Polytope
import EKR.Stretch
import EKR.Vertices
import EKR.Realizations
import EKR.AntiprismFamilies
import EKR.SimplePolytopes
import EKR.Girard
import EKR.SolidAngle
import EKR.Octahedron
import EKR.OctahedronWeights
import EKR.Switch
import EKR.Antiprism
import EKR.Prism
import EKR.PrismWeights
import EKR.RegularFace
import EKR.Frame
import EKR.FrameWeights
import EKR.Checker
import EKR.UniformData
import EKR.Frustum
import EKR.UniformSmall
import EKR.TruncatedIcosidodecahedron
import EKR.SnubDodecahedron
import EKR.PrismExtra
import EKR.Centring
import EKR.Trig
import EKR.Decimals
import EKR.OctahedronFamilies
import EKR.AnyDimension
import EKR.HigherPartTwo
import EKR.Triangular

namespace Realize.Check

/-- **Theorem 6.2 for the Platonic and Archimedean solids.** (The prisms are in `PrismWeights`, the
antiprisms in `Antiprism`.) See `Line` for what each line says. -/
theorem platonic_and_archimedean :
    Line Uniform.tetrahedron tetrahedronX .nonstar 0.7500 1.0000 ∧
    Line Uniform.cube cubeX .star 0.5000 0.5000 ∧
    Line Uniform.octahedron octahedronX .tie 0.5000 0.5000 ∧
    Line Uniform.dodecahedron dodecahedronX .star 0.2500 0.2500 ∧
    Line Uniform.icosahedron icosahedronX .star 0.2500 0.2500 ∧
    Line Uniform.truncatedTetrahedron truncatedTetrahedronX .nonstar 0.4704 0.8814 ∧
    Line Uniform.cuboctahedron cuboctahedronX .nonstar 0.3041 0.3684 ∧
    Line Uniform.truncatedCube truncatedCubeX .nonstar 0.3139 0.4650 ∧
    Line Uniform.truncatedOctahedron truncatedOctahedronX .star 0.2323 0.2323 ∧
    Line Uniform.rhombicuboctahedron rhombicuboctahedronX .tie 0.1601 0.1601 ∧
    Line Uniform.truncatedCuboctahedron truncatedCuboctahedronX .star 0.1373 0.1373 ∧
    Line Uniform.snubCube snubCubeX .star 0.1378 0.1378 ∧
    Line Uniform.icosidodecahedron icosidodecahedronX .nonstar 0.1476 0.1928 ∧
    Line Uniform.truncatedDodecahedron truncatedDodecahedronX .nonstar 0.1573 0.2340 ∧
    Line Uniform.truncatedIcosahedron truncatedIcosahedronX .star 0.0953 0.0953 ∧
    Line Uniform.rhombicosidodecahedron rhombicosidodecahedronX .star 0.0701 0.0701 ∧
    Line Uniform.truncatedIcosidodecahedron truncatedIcosidodecahedronX .star 0.0651 0.0651 ∧
    Line Uniform.snubDodecahedron snubDodecahedronX .star 0.0626 0.0626 :=
  ⟨tetrahedron, cube, octahedron, dodecahedron, icosahedron, truncatedTetrahedron, cuboctahedron, truncatedCube, truncatedOctahedron, rhombicuboctahedron, truncatedCuboctahedron, snubCube, icosidodecahedron, truncatedDodecahedron, truncatedIcosahedron, rhombicosidodecahedron, truncatedIcosidodecahedron, snubDodecahedron⟩

end Realize.Check

#print axioms Realize.Realization.part_one
#print axioms Realize.Realization.part_two
#print axioms Realize.Realization.classes
#print axioms Realize.Realization.flag
#print axioms Realize.Realization.recentre
#print axioms Realize.Realization.weight_pos
#print axioms Realize.Realization.sum_weight
#print axioms Realize.Realization.no_five
#print axioms Realize.Realization.simple_types
#print axioms Realize.Prism.each
#print axioms Realize.Prism.even
#print axioms Realize.Prism.weights
#print axioms Realize.Prism.big
#print axioms Realize.Prism.small
#print axioms Realize.solid_angle
#print axioms Realize.Octa.centroid_eq
#print axioms Realize.Octa.weight_eq
#print axioms Realize.Octa.switch
#print axioms Realize.Switch.switch
#print axioms Realize.Anti.solid
#print axioms Realize.Anti.equal_weights
#print axioms Realize.Anti.tie
#print axioms Realize.Regular.area
#print axioms Realize.Check.Frustum.example_5_7
#print axioms Realize.Check.platonic_and_archimedean
#print axioms Antiprisms.meet_iff
#print axioms Antiprisms.clique_card
#print axioms Antiprisms.triple_cases
#print axioms Antiprisms.max_value
#print axioms Antiprisms.tie_value
#print axioms Antiprisms.tie_count
#print axioms Antiprisms.tie_count_three
#print axioms Antiprisms.rotation_gap
#print axioms Heavier.more_sides_heavier
#print axioms Solids.optimal_iff
#print axioms Solids.count_ties
#print axioms General.stars_win_iff
#print axioms General.prism_optimal
#print axioms Realize.Prism.count
#print axioms Realize.Prism.Right.even
#print axioms Realize.Trig.example_3_6
#print axioms Realize.Trig.at_b32
#print axioms Realize.Trig.at_b52
#print axioms Realize.Realization.centre_section
#print axioms Realize.centroid_bound
#print axioms Realize.OctaFamilies.every_maximal_family
#print axioms Realize.OctaFamilies.sixteen
#print axioms Realize.OctaFamilies.decimals
#print axioms Realize.AnyDim.Realization.recentre
#print axioms Realize.AnyDim.every_dimension
#print axioms Realize.AnyDim.ofSolid_weight
#print axioms Realize.Realization.triangle_nonconformal
#print axioms Realize.Realization.triangle_no_star
#print axioms Realize.AnyDim.every_dimension_two
