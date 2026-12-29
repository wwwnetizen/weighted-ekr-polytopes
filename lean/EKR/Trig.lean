/-
  Proved rational bounds for sines, cosines and angles, used for the decimals in the paper.
-/
import EKR.Switch
set_option linter.all false
set_option linter.deprecated false

open Set
open scoped Real
namespace Realize.Trig

/-- the Taylor polynomials of cos and sin of degree 10 and 11, and a bound for the error -/
def pc (x : ℚ) : ℚ := 1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800
def ps (x : ℚ) : ℚ := x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800
def err (x : ℚ) : ℚ := x^12 * (13 / (479001600 * 12))

theorem taylor {x : ℚ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    |Real.cos x - pc x| ≤ err x ∧ |Real.sin x - ps x| ≤ err x := by
  have x0 : (0:ℝ) ≤ x := by exact_mod_cast h0
  have x1 : (x:ℝ) ≤ 1 := by exact_mod_cast h1
  have n : ‖((x:ℝ) : ℂ) * Complex.I‖ = x := by simp [abs_of_nonneg x0]
  have b := Complex.exp_bound (x := ((x:ℝ) : ℂ) * Complex.I) (by rw [n]; exact x1) (n := 12) (by norm_num)
  rw [n] at b
  set P : ℂ := ∑ m ∈ Finset.range 12, (((x:ℝ) : ℂ) * Complex.I) ^ m / (m.factorial : ℂ) with hP
  have eP : P = ((pc x : ℚ) : ℝ) + ((ps x : ℚ) : ℝ) * Complex.I := by
    have i2 := Complex.I_sq
    have i3 : Complex.I ^ 3 = - Complex.I := by rw [pow_succ, i2]; ring
    have i4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * i2
    have i5 : Complex.I ^ 5 = Complex.I := by linear_combination Complex.I * i4
    have i6 : Complex.I ^ 6 = -1 := by linear_combination Complex.I ^ 2 * i4 + i2
    have i7 : Complex.I ^ 7 = -Complex.I := by linear_combination Complex.I ^ 3 * i4 + i3
    have i8 : Complex.I ^ 8 = 1 := by linear_combination (Complex.I ^ 4 + 1) * i4
    have i9 : Complex.I ^ 9 = Complex.I := by linear_combination Complex.I * i8
    have i10 : Complex.I ^ 10 = -1 := by linear_combination Complex.I ^ 2 * i8 + i2
    have i11 : Complex.I ^ 11 = -Complex.I := by linear_combination Complex.I ^ 3 * i8 + i3
    rw [hP]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, mul_pow, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, Nat.factorial, pc, ps]
    push_cast; ring
  have ex : Complex.exp (((x:ℝ) : ℂ) * Complex.I) = ((Real.cos x : ℝ) : ℂ) + ((Real.sin x : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I]; push_cast; rfl
  have e : ((x:ℝ) ^ 12 * (((Nat.succ 12 : ℕ) : ℝ) * (((Nat.factorial 12 : ℕ) : ℝ) * ((12 : ℕ) : ℝ))⁻¹)) = ((err x : ℚ) : ℝ) := by
    unfold err; push_cast; norm_num [Nat.factorial]
  rw [e, ex, eP] at b
  have d : ((Real.cos x : ℝ) : ℂ) + ((Real.sin x : ℝ) : ℂ) * Complex.I - (((pc x : ℚ) : ℝ) + ((ps x : ℚ) : ℝ) * Complex.I)
      = ⟨Real.cos x - (pc x : ℚ), Real.sin x - (ps x : ℚ)⟩ := by
    generalize Real.cos (x:ℝ) = u; generalize Real.sin (x:ℝ) = v
    apply Complex.ext <;> simp
  rw [d] at b
  exact ⟨(Complex.abs_re_le_norm ⟨Real.cos x - (pc x : ℚ), Real.sin x - (ps x : ℚ)⟩).trans b,
    (Complex.abs_im_le_norm ⟨Real.cos x - (pc x : ℚ), Real.sin x - (ps x : ℚ)⟩).trans b⟩

/-- bounds cl ≤ cos ≤ cu and sl ≤ sin ≤ su -/
structure Bd where
  cl : ℚ
  cu : ℚ
  sl : ℚ
  su : ℚ
def Bd.Ok (b : Bd) (x : ℝ) : Prop := (b.cl:ℝ) ≤ Real.cos x ∧ Real.cos x ≤ b.cu ∧ (b.sl:ℝ) ≤ Real.sin x ∧ Real.sin x ≤ b.su
def Bd.pos (b : Bd) : Bool := decide (0 ≤ b.cl ∧ 0 ≤ b.sl)
def Bd.dbl (b : Bd) : Bd := ⟨2 * b.cl^2 - 1, 2 * b.cu^2 - 1, 2 * b.sl * b.cl, 2 * b.su * b.cu⟩
/-- round to 15 digits, outwards -/
def dn (q : ℚ) : ℚ := (⌊q * 10^15⌋ : ℚ) / 10^15
def up (q : ℚ) : ℚ := (⌈q * 10^15⌉ : ℚ) / 10^15
theorem dn_le (q : ℚ) : dn q ≤ q := by
  unfold dn; rw [div_le_iff₀ (by norm_num)]; exact Int.floor_le _
theorem le_up (q : ℚ) : q ≤ up q := by
  unfold up; rw [le_div_iff₀ (by norm_num)]; exact Int.le_ceil _
def start (x : ℚ) : Bd := ⟨dn (pc x - err x), up (pc x + err x), dn (ps x - err x), up (ps x + err x)⟩

theorem start_ok {x : ℚ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : (start x).Ok x := by
  obtain ⟨a, b⟩ := taylor h0 h1
  rw [abs_le] at a b
  have l1 : ((dn (pc x - err x) : ℚ) : ℝ) ≤ ((pc x - err x : ℚ) : ℝ) := by exact_mod_cast dn_le _
  have l2 : ((pc x + err x : ℚ) : ℝ) ≤ ((up (pc x + err x) : ℚ) : ℝ) := by exact_mod_cast le_up _
  have l3 : ((dn (ps x - err x) : ℚ) : ℝ) ≤ ((ps x - err x : ℚ) : ℝ) := by exact_mod_cast dn_le _
  have l4 : ((ps x + err x : ℚ) : ℝ) ≤ ((up (ps x + err x) : ℚ) : ℝ) := by exact_mod_cast le_up _
  push_cast at l1 l2 l3 l4
  exact ⟨by simp only [start]; linarith, by simp only [start]; linarith, by simp only [start]; linarith, by simp only [start]; linarith⟩

theorem Bd.dbl_ok {b : Bd} {x : ℝ} (h : b.Ok x) (p : b.pos = true) : b.dbl.Ok (2 * x) := by
  obtain ⟨a1, a2, a3, a4⟩ := h
  simp only [Bd.pos, decide_eq_true_eq] at p
  have p1 : (0:ℝ) ≤ b.cl := by exact_mod_cast p.1
  have p2 : (0:ℝ) ≤ b.sl := by exact_mod_cast p.2
  simp only [Bd.Ok, Bd.dbl, Real.cos_two_mul, Real.sin_two_mul]
  push_cast
  have k1 := pow_le_pow_left₀ p1 a1 2
  have k2 := pow_le_pow_left₀ (p1.trans a1) a2 2
  have k3 := mul_le_mul a3 a1 p1 (p2.trans a3)
  have k4 := mul_le_mul a4 a2 (p1.trans a1) ((p2.trans a3).trans a4)
  exact ⟨by linarith, by linarith, by nlinarith, by nlinarith⟩

/-- bounds for cos x and sin x, for x between 0 and 4 -/
def trig (x : ℚ) : Bd := (start (x/4)).dbl.dbl
def trigOk (x : ℚ) : Bool := decide (0 ≤ x ∧ x ≤ 4) && (start (x/4)).pos && (start (x/4)).dbl.pos

theorem trig_ok {x : ℚ} (h : trigOk x = true) : (trig x).Ok x := by
  simp only [trigOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  have := Bd.dbl_ok (Bd.dbl_ok (start_ok (x := x/4) (by linarith) (by linarith)) h2) h3
  rw [show (x:ℝ) = 2 * (2 * ((x/4 : ℚ) : ℝ)) by push_cast; ring]; exact this

/-! ### Angles -/

def piL : ℚ := 3.14159265358979
def piH : ℚ := 3.14159265358980
theorem pi_bd : ((piL : ℚ) : ℝ) < π ∧ π < ((piH : ℚ) : ℝ) := by
  have a := Real.pi_gt_d20; have b := Real.pi_lt_d20
  constructor
  · refine lt_trans ?_ a; unfold piL; norm_num
  · refine lt_trans b ?_; unfold piH; norm_num

/-- a ≤ arg (d + ni) ≤ b, if n lies in [n1, n2] and d in [d1, d2] -/
def argOk (n1 n2 d1 d2 a b : ℚ) : Bool :=
  trigOk a && trigOk b && decide (0 < a ∧ b ≤ 3 ∧ a ≤ 3 ∧ 0 < b ∧ 0 < n1 ∧
    0 < Switch.lo4 n1 n2 (trig a).cl (trig a).cu - Switch.hi4 d1 d2 (trig a).sl (trig a).su ∧
    Switch.hi4 n1 n2 (trig b).cl (trig b).cu - Switch.lo4 d1 d2 (trig b).sl (trig b).su < 0)

theorem arg_unit {a : ℝ} (h0 : 0 < a) (h1 : a ≤ 3) : Complex.arg ⟨Real.cos a, Real.sin a⟩ = a := by
  have := Real.pi_gt_three
  have e : (⟨Real.cos a, Real.sin a⟩ : ℂ) = Complex.cos a + Complex.sin a * Complex.I := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    generalize Real.cos a = u; generalize Real.sin a = v
    apply Complex.ext <;> simp
  rw [e, Complex.arg_cos_add_sin_mul_I ⟨by linarith, by linarith⟩]

theorem arg_bd {n1 n2 d1 d2 a b : ℚ} (h : argOk n1 n2 d1 d2 a b = true) {n d : ℝ} (hn1 : (n1:ℝ) ≤ n) (hn2 : n ≤ n2)
    (hd1 : (d1:ℝ) ≤ d) (hd2 : d ≤ d2) : 0 < n ∧ (a:ℝ) < Complex.arg ⟨d, n⟩ ∧ Complex.arg ⟨d, n⟩ < b := by
  simp only [argOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨ta, tb⟩, a0, b3, a3, b0, n0, h1, h2⟩ := h
  have n0 : (0:ℝ) < n1 := by exact_mod_cast n0
  have p : 0 < n := by linarith
  have a0 : (0:ℝ) < a := by exact_mod_cast a0
  have b0 : (0:ℝ) < b := by exact_mod_cast b0
  have a3 : (a:ℝ) ≤ 3 := by exact_mod_cast a3
  have b3 : (b:ℝ) ≤ 3 := by exact_mod_cast b3
  have p3 := Real.pi_gt_three
  obtain ⟨x1, x2, x3, x4⟩ := trig_ok ta
  obtain ⟨y1, y2, y3, y4⟩ := trig_ok tb
  have h1 : (0:ℝ) < (Switch.lo4 n1 n2 (trig a).cl (trig a).cu : ℚ) - (Switch.hi4 d1 d2 (trig a).sl (trig a).su : ℚ) := by exact_mod_cast h1
  have h2 : ((Switch.hi4 n1 n2 (trig b).cl (trig b).cu : ℚ) : ℝ) - (Switch.lo4 d1 d2 (trig b).sl (trig b).su : ℚ) < 0 := by exact_mod_cast h2
  have k1 := (Switch.mul4 hn1 hn2 x1 x2).1
  have k2 := (Switch.mul4 hd1 hd2 x3 x4).2
  have k3 := (Switch.mul4 hn1 hn2 y1 y2).2
  have k4 := (Switch.mul4 hd1 hd2 y3 y4).1
  have sa := Real.sin_pos_of_pos_of_lt_pi a0 (by linarith)
  have sb := Real.sin_pos_of_pos_of_lt_pi b0 (by linarith)
  refine ⟨p, ?_, ?_⟩
  · have := (Switch.arg_cmp (x := d) (y := n) (x' := Real.cos a) (y' := Real.sin a) p sa).2 (by linarith)
    rwa [arg_unit a0 a3] at this
  · have := (Switch.arg_cmp (x := Real.cos b) (y := Real.sin b) (x' := d) (y' := n) sb p).2 (by linarith)
    rwa [arg_unit b0 b3] at this

/-- the same for the weight 2 arg / 4π -/
theorem weight_bd {n1 n2 d1 d2 a b : ℚ} (h : argOk n1 n2 d1 d2 a b = true) {n d : ℝ} (hn1 : (n1:ℝ) ≤ n) (hn2 : n ≤ n2)
    (hd1 : (d1:ℝ) ≤ d) (hd2 : d ≤ d2) :
    ((a / (2 * piH) : ℚ) : ℝ) ≤ 2 * Complex.arg ⟨d, n⟩ / (4 * π) ∧ 2 * Complex.arg ⟨d, n⟩ / (4 * π) ≤ ((b / (2 * piL) : ℚ) : ℝ) := by
  obtain ⟨p, h1, h2⟩ := arg_bd h hn1 hn2 hd1 hd2
  obtain ⟨p1, p2⟩ := pi_bd
  have pL : (0:ℝ) < (piL : ℚ) := by unfold piL; norm_num
  have pp := Real.pi_pos
  have a0 := Solids.arg_pos (x := d) p
  have e : 2 * Complex.arg ⟨d, n⟩ / (4 * π) = Complex.arg ⟨d, n⟩ / (2 * π) := by field_simp; ring
  have b0 : (0:ℝ) ≤ b := by linarith
  rw [e]; push_cast
  constructor
  · exact div_le_div₀ a0.le h1.le (by positivity) (by linarith)
  · exact div_le_div₀ b0 h2.le (by positivity) (by linarith)

end Realize.Trig
