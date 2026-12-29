/-
  Theorem 6.2 for sixteen of the eighteen solids.
-/
import EKR.UniformData
set_option linter.all false
set_option linter.deprecated false

open Set
open scoped Real
namespace Realize.Check

theorem tetrahedron : Line Uniform.tetrahedron tetrahedronX .nonstar 0.7500 1.0000 := line root2_ok root2_cos (by decide +kernel) (by decide +kernel) (by decide +kernel) Uniform.tetrahedron_ok (by compare_ Uniform.tetrahedron) [(10471974/10000000, 10471978/10000000)] (by decide +kernel)
theorem cube : Line Uniform.cube cubeX .star 0.5000 0.5000 := line root2_ok root2_cos (by decide +kernel) (by decide +kernel) (by decide +kernel) Uniform.cube_ok (by compare_ Uniform.cube) [(10471974/10000000, 10471978/10000000)] (by decide +kernel)
theorem octahedron : Line Uniform.octahedron octahedronX .tie 0.5000 0.5000 := line root2_ok root2_cos (by decide +kernel) (by decide +kernel) (by decide +kernel) Uniform.octahedron_ok (by compare_ Uniform.octahedron) [(15707961/10000000, 15707965/10000000)] (by decide +kernel)
theorem dodecahedron : Line Uniform.dodecahedron dodecahedronX .star 0.2500 0.2500 := line golden_ok golden_cos (by decide +kernel) (by decide +kernel) (by decide +kernel) Uniform.dodecahedron_ok (by compare_ Uniform.dodecahedron) [(10471974/10000000, 10471978/10000000)] (by decide +kernel)
theorem icosahedron : Line Uniform.icosahedron icosahedronX .star 0.2500 0.2500 := line golden_ok golden_cos (by decide +kernel) (by decide +kernel) (by decide +kernel) Uniform.icosahedron_ok (by compare_ Uniform.icosahedron) [(18849554/10000000, 18849558/10000000)] (by decide +kernel)
theorem truncatedTetrahedron : Line Uniform.truncatedTetrahedron truncatedTetrahedronX .nonstar 0.4704 0.8814 := line root2_ok root2_cos (by decide +kernel) (by decide +kernel) (by decide +kernel) Uniform.truncatedTetrahedron_ok (by compare_ Uniform.truncatedTetrahedron) [(19702214/10000000, 19702218/10000000), (5856853/10000000, 5856857/10000000)] (by decide +kernel)
theorem cuboctahedron : Line Uniform.cuboctahedron cuboctahedronX .nonstar 0.3041 0.3684 := line root2_ok root2_cos (by decide +kernel) (by decide +kernel) (by decide +kernel) Uniform.cuboctahedron_ok (by compare_ Uniform.cuboctahedron) [(19106330/10000000, 19106334/10000000), (12309592/10000000, 12309596/10000000)] (by decide +kernel)
theorem truncatedCube : Line Uniform.truncatedCube truncatedCubeX .nonstar 0.3139 0.4650 := line root2_ok root2_cos (by decide +kernel) (by decide +kernel) (by decide +kernel) Uniform.truncatedCube_ok (by compare_ Uniform.truncatedCube) [(20455356/10000000, 20455360/10000000), (5480282/10000000, 5480286/10000000)] (by decide +kernel)
theorem truncatedOctahedron : Line Uniform.truncatedOctahedron truncatedOctahedronX .star 0.2323 0.2323 := line root2_ok root2_cos (by decide +kernel) (by decide +kernel) (by decide +kernel) Uniform.truncatedOctahedron_ok (by compare_ Uniform.truncatedOctahedron) [(14594551/10000000, 14594555/10000000), (8410685/10000000, 8410689/10000000)] (by decide +kernel)
theorem rhombicuboctahedron : Line Uniform.rhombicuboctahedron rhombicuboctahedronX .tie 0.1601 0.1601 := line root2_ok root2_cos (by decide +kernel) (by decide +kernel) (by decide +kernel) Uniform.rhombicuboctahedron_ok (by compare_ Uniform.rhombicuboctahedron) [(20117217/10000000, 20117221/10000000), (14238209/10000000, 14238213/10000000)] (by decide +kernel)
theorem truncatedCuboctahedron : Line Uniform.truncatedCuboctahedron truncatedCuboctahedronX .star 0.1373 0.1373 := line root2_ok root2_cos (by decide +kernel) (by decide +kernel) (by decide +kernel) Uniform.truncatedCuboctahedron_ok (by compare_ Uniform.truncatedCuboctahedron) [(15219612/10000000, 15219616/10000000), (9603619/10000000, 9603623/10000000), (6592690/10000000, 6592694/10000000)] (by decide +kernel)
theorem snubCube : Line Uniform.snubCube snubCubeX .star 0.1378 0.1378 := by
  obtain ⟨α, h⟩ := snubC_ok
  exact line h (snubC_cos α) (by decide +kernel) (by decide +kernel) (by decide +kernel) Uniform.snubCube_ok (by compare_ Uniform.snubCube) [(20038485/10000000, 20038489/10000000), (14093829/10000000, 14093833/10000000)] (by decide +kernel)
theorem icosidodecahedron : Line Uniform.icosidodecahedron icosidodecahedronX .nonstar 0.1476 0.1928 := line golden_ok golden_cos (by decide +kernel) (by decide +kernel) (by decide +kernel) Uniform.icosidodecahedron_ok (by compare_ Uniform.icosidodecahedron) [(20344437/10000000, 20344441/10000000), (11071485/10000000, 11071489/10000000)] (by decide +kernel)
theorem truncatedDodecahedron : Line Uniform.truncatedDodecahedron truncatedDodecahedronX .nonstar 0.1573 0.2340 := line golden_ok golden_cos (by decide +kernel) (by decide +kernel) (by decide +kernel) Uniform.truncatedDodecahedron_ok (by compare_ Uniform.truncatedDodecahedron) [(20776284/10000000, 20776288/10000000), (5319818/10000000, 5319822/10000000)] (by decide +kernel)
theorem truncatedIcosahedron : Line Uniform.truncatedIcosahedron truncatedIcosahedronX .star 0.0953 0.0953 := line golden_ok golden_cos (by decide +kernel) (by decide +kernel) (by decide +kernel) Uniform.truncatedIcosahedron_ok (by compare_ Uniform.truncatedIcosahedron) [(11976224/10000000, 11976228/10000000), (9719848/10000000, 9719852/10000000)] (by decide +kernel)
theorem rhombicosidodecahedron : Line Uniform.rhombicosidodecahedron rhombicosidodecahedronX .star 0.0701 0.0701 := line golden_ok golden_cos (by decide +kernel) (by decide +kernel) (by decide +kernel) Uniform.rhombicosidodecahedron_ok (by compare_ Uniform.rhombicosidodecahedron) [(20641776/10000000, 20641780/10000000), (15179852/10000000, 15179856/10000000), (11830365/10000000, 11830369/10000000)] (by decide +kernel)

end Realize.Check
