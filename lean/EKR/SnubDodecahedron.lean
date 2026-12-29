/-
  Theorem 6.2 for the snub dodecahedron. The check is cut into pieces to save memory.
-/
import EKR.UniformData
set_option linter.all false
set_option linter.deprecated false

open Set
open scoped Real
namespace Realize.Check

theorem snubDodecahedron_f0 : Upto (chkFace Uniform.snubDodecahedron snubDodecahedronX) 0 8 := by decide +kernel
theorem snubDodecahedron_f8 : Upto (chkFace Uniform.snubDodecahedron snubDodecahedronX) 8 8 := by decide +kernel
theorem snubDodecahedron_f16 : Upto (chkFace Uniform.snubDodecahedron snubDodecahedronX) 16 8 := by decide +kernel
theorem snubDodecahedron_f24 : Upto (chkFace Uniform.snubDodecahedron snubDodecahedronX) 24 8 := by decide +kernel
theorem snubDodecahedron_f32 : Upto (chkFace Uniform.snubDodecahedron snubDodecahedronX) 32 8 := by decide +kernel
theorem snubDodecahedron_f40 : Upto (chkFace Uniform.snubDodecahedron snubDodecahedronX) 40 8 := by decide +kernel
theorem snubDodecahedron_f48 : Upto (chkFace Uniform.snubDodecahedron snubDodecahedronX) 48 8 := by decide +kernel
theorem snubDodecahedron_f56 : Upto (chkFace Uniform.snubDodecahedron snubDodecahedronX) 56 8 := by decide +kernel
theorem snubDodecahedron_f64 : Upto (chkFace Uniform.snubDodecahedron snubDodecahedronX) 64 8 := by decide +kernel
theorem snubDodecahedron_f72 : Upto (chkFace Uniform.snubDodecahedron snubDodecahedronX) 72 8 := by decide +kernel
theorem snubDodecahedron_f80 : Upto (chkFace Uniform.snubDodecahedron snubDodecahedronX) 80 8 := by decide +kernel
theorem snubDodecahedron_f88 : Upto (chkFace Uniform.snubDodecahedron snubDodecahedronX) 88 4 := by decide +kernel
theorem snubDodecahedron_v0 : Upto (chkVert Uniform.snubDodecahedron) 0 30 := by decide +kernel
theorem snubDodecahedron_v30 : Upto (chkVert Uniform.snubDodecahedron) 30 30 := by decide +kernel
theorem snubDodecahedron_p0 : Upto (chkPt snubDodecahedronX) 0 30 := by decide +kernel
theorem snubDodecahedron_p30 : Upto (chkPt snubDodecahedronX) 30 30 := by decide +kernel
theorem snubDodecahedron_r0 : Upto (chkReg Uniform.snubDodecahedron snubDodecahedronX) 0 8 := by decide +kernel
theorem snubDodecahedron_r8 : Upto (chkReg Uniform.snubDodecahedron snubDodecahedronX) 8 8 := by decide +kernel
theorem snubDodecahedron_r16 : Upto (chkReg Uniform.snubDodecahedron snubDodecahedronX) 16 8 := by decide +kernel
theorem snubDodecahedron_r24 : Upto (chkReg Uniform.snubDodecahedron snubDodecahedronX) 24 8 := by decide +kernel
theorem snubDodecahedron_r32 : Upto (chkReg Uniform.snubDodecahedron snubDodecahedronX) 32 8 := by decide +kernel
theorem snubDodecahedron_r40 : Upto (chkReg Uniform.snubDodecahedron snubDodecahedronX) 40 8 := by decide +kernel
theorem snubDodecahedron_r48 : Upto (chkReg Uniform.snubDodecahedron snubDodecahedronX) 48 8 := by decide +kernel
theorem snubDodecahedron_r56 : Upto (chkReg Uniform.snubDodecahedron snubDodecahedronX) 56 8 := by decide +kernel
theorem snubDodecahedron_r64 : Upto (chkReg Uniform.snubDodecahedron snubDodecahedronX) 64 8 := by decide +kernel
theorem snubDodecahedron_r72 : Upto (chkReg Uniform.snubDodecahedron snubDodecahedronX) 72 8 := by decide +kernel
theorem snubDodecahedron_r80 : Upto (chkReg Uniform.snubDodecahedron snubDodecahedronX) 80 8 := by decide +kernel
theorem snubDodecahedron_r88 : Upto (chkReg Uniform.snubDodecahedron snubDodecahedronX) 88 4 := by decide +kernel
theorem snubDodecahedron_check : uniOk Uniform.snubDodecahedron snubDodecahedronX = true :=
  assemble 92 60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (((((((((((snubDodecahedron_f0.join snubDodecahedron_f8).join snubDodecahedron_f16).join snubDodecahedron_f24).join snubDodecahedron_f32).join snubDodecahedron_f40).join snubDodecahedron_f48).join snubDodecahedron_f56).join snubDodecahedron_f64).join snubDodecahedron_f72).join snubDodecahedron_f80).join snubDodecahedron_f88)
    (snubDodecahedron_v0.join snubDodecahedron_v30)
    (snubDodecahedron_p0.join snubDodecahedron_p30)
    (((((((((((snubDodecahedron_r0.join snubDodecahedron_r8).join snubDodecahedron_r16).join snubDodecahedron_r24).join snubDodecahedron_r32).join snubDodecahedron_r40).join snubDodecahedron_r48).join snubDodecahedron_r56).join snubDodecahedron_r64).join snubDodecahedron_r72).join snubDodecahedron_r80).join snubDodecahedron_r88)
theorem snubDodecahedron : Line Uniform.snubDodecahedron snubDodecahedronX .star 0.0626 0.0626 := by
  obtain ⟨α, h, h'⟩ := snubD_ok
  exact line h (snubD_cos h h') snubDodecahedron_check (by decide +kernel) (by decide +kernel) Uniform.snubDodecahedron_ok (by compare_ Uniform.snubDodecahedron) [(20618728/10000000, 20618732/10000000), (11772856/10000000, 11772860/10000000)] (by decide +kernel)

end Realize.Check
