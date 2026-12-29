/-
  Theorem 6.2 for the truncated icosidodecahedron. The check is cut into pieces to save memory.
-/
import EKR.UniformData
set_option linter.all false
set_option linter.deprecated false

open Set
open scoped Real
namespace Realize.Check

theorem truncatedIcosidodecahedron_f0 : Upto (chkFace Uniform.truncatedIcosidodecahedron truncatedIcosidodecahedronX) 0 8 := by decide +kernel
theorem truncatedIcosidodecahedron_f8 : Upto (chkFace Uniform.truncatedIcosidodecahedron truncatedIcosidodecahedronX) 8 8 := by decide +kernel
theorem truncatedIcosidodecahedron_f16 : Upto (chkFace Uniform.truncatedIcosidodecahedron truncatedIcosidodecahedronX) 16 8 := by decide +kernel
theorem truncatedIcosidodecahedron_f24 : Upto (chkFace Uniform.truncatedIcosidodecahedron truncatedIcosidodecahedronX) 24 8 := by decide +kernel
theorem truncatedIcosidodecahedron_f32 : Upto (chkFace Uniform.truncatedIcosidodecahedron truncatedIcosidodecahedronX) 32 8 := by decide +kernel
theorem truncatedIcosidodecahedron_f40 : Upto (chkFace Uniform.truncatedIcosidodecahedron truncatedIcosidodecahedronX) 40 8 := by decide +kernel
theorem truncatedIcosidodecahedron_f48 : Upto (chkFace Uniform.truncatedIcosidodecahedron truncatedIcosidodecahedronX) 48 8 := by decide +kernel
theorem truncatedIcosidodecahedron_f56 : Upto (chkFace Uniform.truncatedIcosidodecahedron truncatedIcosidodecahedronX) 56 6 := by decide +kernel
theorem truncatedIcosidodecahedron_v0 : Upto (chkVert Uniform.truncatedIcosidodecahedron) 0 30 := by decide +kernel
theorem truncatedIcosidodecahedron_v30 : Upto (chkVert Uniform.truncatedIcosidodecahedron) 30 30 := by decide +kernel
theorem truncatedIcosidodecahedron_v60 : Upto (chkVert Uniform.truncatedIcosidodecahedron) 60 30 := by decide +kernel
theorem truncatedIcosidodecahedron_v90 : Upto (chkVert Uniform.truncatedIcosidodecahedron) 90 30 := by decide +kernel
theorem truncatedIcosidodecahedron_p0 : Upto (chkPt truncatedIcosidodecahedronX) 0 30 := by decide +kernel
theorem truncatedIcosidodecahedron_p30 : Upto (chkPt truncatedIcosidodecahedronX) 30 30 := by decide +kernel
theorem truncatedIcosidodecahedron_p60 : Upto (chkPt truncatedIcosidodecahedronX) 60 30 := by decide +kernel
theorem truncatedIcosidodecahedron_p90 : Upto (chkPt truncatedIcosidodecahedronX) 90 30 := by decide +kernel
theorem truncatedIcosidodecahedron_r0 : Upto (chkReg Uniform.truncatedIcosidodecahedron truncatedIcosidodecahedronX) 0 8 := by decide +kernel
theorem truncatedIcosidodecahedron_r8 : Upto (chkReg Uniform.truncatedIcosidodecahedron truncatedIcosidodecahedronX) 8 8 := by decide +kernel
theorem truncatedIcosidodecahedron_r16 : Upto (chkReg Uniform.truncatedIcosidodecahedron truncatedIcosidodecahedronX) 16 8 := by decide +kernel
theorem truncatedIcosidodecahedron_r24 : Upto (chkReg Uniform.truncatedIcosidodecahedron truncatedIcosidodecahedronX) 24 8 := by decide +kernel
theorem truncatedIcosidodecahedron_r32 : Upto (chkReg Uniform.truncatedIcosidodecahedron truncatedIcosidodecahedronX) 32 8 := by decide +kernel
theorem truncatedIcosidodecahedron_r40 : Upto (chkReg Uniform.truncatedIcosidodecahedron truncatedIcosidodecahedronX) 40 8 := by decide +kernel
theorem truncatedIcosidodecahedron_r48 : Upto (chkReg Uniform.truncatedIcosidodecahedron truncatedIcosidodecahedronX) 48 8 := by decide +kernel
theorem truncatedIcosidodecahedron_r56 : Upto (chkReg Uniform.truncatedIcosidodecahedron truncatedIcosidodecahedronX) 56 6 := by decide +kernel
theorem truncatedIcosidodecahedron_check : uniOk Uniform.truncatedIcosidodecahedron truncatedIcosidodecahedronX = true :=
  assemble 62 120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (((((((truncatedIcosidodecahedron_f0.join truncatedIcosidodecahedron_f8).join truncatedIcosidodecahedron_f16).join truncatedIcosidodecahedron_f24).join truncatedIcosidodecahedron_f32).join truncatedIcosidodecahedron_f40).join truncatedIcosidodecahedron_f48).join truncatedIcosidodecahedron_f56)
    (((truncatedIcosidodecahedron_v0.join truncatedIcosidodecahedron_v30).join truncatedIcosidodecahedron_v60).join truncatedIcosidodecahedron_v90)
    (((truncatedIcosidodecahedron_p0.join truncatedIcosidodecahedron_p30).join truncatedIcosidodecahedron_p60).join truncatedIcosidodecahedron_p90)
    (((((((truncatedIcosidodecahedron_r0.join truncatedIcosidodecahedron_r8).join truncatedIcosidodecahedron_r16).join truncatedIcosidodecahedron_r24).join truncatedIcosidodecahedron_r32).join truncatedIcosidodecahedron_r40).join truncatedIcosidodecahedron_r48).join truncatedIcosidodecahedron_r56)
theorem truncatedIcosidodecahedron : Line Uniform.truncatedIcosidodecahedron truncatedIcosidodecahedronX .star 0.0651 0.0651 := line golden_ok golden_cos truncatedIcosidodecahedron_check (by decide +kernel) (by decide +kernel) Uniform.truncatedIcosidodecahedron_ok (by compare_ Uniform.truncatedIcosidodecahedron) [(15531998/10000000, 15532002/10000000), (10164432/10000000, 10164436/10000000), (5719491/10000000, 5719495/10000000)] (by decide +kernel)

end Realize.Check
