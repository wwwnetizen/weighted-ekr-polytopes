/-
  Equation (1); the weights sum to 1; symmetry.
-/
import EKR.Girard
set_option linter.all false
set_option linter.deprecated false

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Real
namespace Realize

/-- cross product -/
noncomputable def cr (u v : E) : E := !₂[u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]
theorem inn (u v : E) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
theorem cr_inn (u v x : E) : ⟪cr u v, x⟫ = (u 1 * v 2 - u 2 * v 1) * x 0 + (u 2 * v 0 - u 0 * v 2) * x 1 +
    (u 0 * v 1 - u 1 * v 0) * x 2 := by rw [inn]; rfl
theorem cr_cr (u v x y : E) : ⟪cr u v, cr x y⟫ = ⟪u, x⟫ * ⟪v, y⟫ - ⟪u, y⟫ * ⟪v, x⟫ := by
  rw [cr_inn, inn, inn, inn, inn]; simp only [cr]; simp; ring

/-- determinant of three vectors -/
noncomputable def det (r s t : E) : ℝ := ⟪cr r s, t⟫

theorem det_sq (r s t : E) : det r s t ^ 2 = ‖r‖ ^ 2 * ‖s‖ ^ 2 * ‖t‖ ^ 2 + 2 * ⟪r, s⟫ * ⟪s, t⟫ * ⟪t, r⟫ -
    ‖r‖ ^ 2 * ⟪s, t⟫ ^ 2 - ‖s‖ ^ 2 * ⟪t, r⟫ ^ 2 - ‖t‖ ^ 2 * ⟪r, s⟫ ^ 2 := by
  rw [det, cr_inn]; simp only [← real_inner_self_eq_norm_sq, inn]; ring

/-- the denominator in the formula of van Oosterom and Strackee -/
noncomputable def den (r s t : E) : ℝ := ‖r‖ * ‖s‖ * ‖t‖ + ⟪r, s⟫ * ‖t‖ + ⟪s, t⟫ * ‖r‖ + ⟪t, r⟫ * ‖s‖

theorem pi_sub_angle {m n : E} {z : ℂ} (h0 : 0 < z.im) (h1 : z.re = -⟪m, n⟫) (h2 : ‖z‖ = ‖m‖ * ‖n‖) :
    π - InnerProductGeometry.angle m n = z.arg := by
  rw [Complex.arg_of_im_pos h0, h1, h2, neg_div, Real.arccos_neg]; rfl

/-- the algebra behind the formula -/
theorem alg {a b c p q o d : ℝ} (hd : d ^ 2 = a ^ 2 * b ^ 2 * c ^ 2 + 2 * p * q * o - a ^ 2 * q ^ 2 - b ^ 2 * o ^ 2 - c ^ 2 * p ^ 2) :
    (⟨q * a ^ 2 - p * o, d * a⟩ : ℂ) * ⟨o * b ^ 2 - p * q, d * b⟩ * ⟨p * c ^ 2 - q * o, d * c⟩ =
      -(((a * b - p) * (b * c - q) * (c * a - o) / 2 : ℝ) : ℂ) * (⟨a * b * c + p * c + q * a + o * b, d⟩ : ℂ) ^ 2 := by
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.mul_im, pow_two, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]
    linear_combination (-(-(-a^2*b^2*c^2 - a^2*b*c*q - a*b^2*c*o - a*b*c^2*p + a*b*o*q + a*c*p*q + b*c*o*p + o*p*q)/2)) * hd
  · simp only [Complex.mul_re, Complex.mul_im, pow_two, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]
    linear_combination (-(a * b * c * d)) * hd

/-- **The formula of van Oosterom and Strackee** for a positively oriented triangle: the
directions strictly between r, s and t take up 2 atan2(N, D) / 4π of the sphere. -/
theorem triangle {r s t : E} (h : 0 < det r s t) :
    ang (half (cr s t) ∩ half (cr t r) ∩ half (cr r s)) = 2 * Complex.arg ⟨den r s t, det r s t⟩ / (4 * π) := by
  have pp := Real.pi_pos
  set d := det r s t with hd
  have d1 : ⟪cr s t, r⟫ = d := by rw [hd, det, cr_inn, cr_inn]; ring
  have d2 : ⟪cr t r, s⟫ = d := by rw [hd, det, cr_inn, cr_inn]; ring
  have nz : ∀ {x y z : E}, ⟪cr x y, z⟫ = d → cr x y ≠ 0 ∧ x ≠ 0 ∧ y ≠ 0 := by
    intro x y z e
    refine ⟨?_, ?_, ?_⟩ <;> rintro z0
    · rw [z0, inner_zero_left] at e; linarith
    · rw [cr_inn, z0] at e; simp at e; linarith
    · rw [cr_inn, z0] at e; simp at e; linarith
  obtain ⟨na, s0, t0⟩ := nz d1
  obtain ⟨nb, -, r0⟩ := nz d2
  obtain ⟨nc, -, -⟩ := nz (z := t) (x := r) (y := s) rfl
  have ra : 0 < ‖r‖ := norm_pos_iff.2 r0
  have rb : 0 < ‖s‖ := norm_pos_iff.2 s0
  have rc : 0 < ‖t‖ := norm_pos_iff.2 t0
  have D2 := det_sq r s t
  rw [← hd] at D2
  set a := ‖r‖
  set b := ‖s‖
  set c := ‖t‖
  set p := ⟪r, s⟫ with hp
  set q := ⟪s, t⟫ with hq
  set o := ⟪t, r⟫ with ho
  have rr : ⟪r, r⟫ = a ^ 2 := real_inner_self_eq_norm_sq r
  have ss : ⟪s, s⟫ = b ^ 2 := real_inner_self_eq_norm_sq s
  have tt : ⟪t, t⟫ = c ^ 2 := real_inner_self_eq_norm_sq t
  have hp' : ⟪s, r⟫ = p := real_inner_comm _ _
  have hq' : ⟪t, s⟫ = q := real_inner_comm _ _
  have ho' : ⟪r, t⟫ = o := real_inner_comm _ _
  have Na : ‖cr s t‖ ^ 2 = b ^ 2 * c ^ 2 - q ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, cr_cr, ss, tt, hq', ← hq]; ring
  have Nb : ‖cr t r‖ ^ 2 = c ^ 2 * a ^ 2 - o ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, cr_cr, rr, tt, ho', ← ho]; ring
  have Nc : ‖cr r s‖ ^ 2 = a ^ 2 * b ^ 2 - p ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, cr_cr, rr, ss, hp', ← hp]; ring
  have nm : ∀ (x y : ℝ) (m n : E), x ^ 2 + y ^ 2 = ‖m‖ ^ 2 * ‖n‖ ^ 2 → ‖(⟨x, y⟩ : ℂ)‖ = ‖m‖ * ‖n‖ := by
    intro x y m n h
    rw [Complex.norm_def, Complex.normSq_mk, show x * x + y * y = (‖m‖ * ‖n‖) ^ 2 by rw [mul_pow, ← h]; ring,
      Real.sqrt_sq (by positivity)]
  set zr : ℂ := ⟨q * a ^ 2 - p * o, d * a⟩ with hzr
  set zs : ℂ := ⟨o * b ^ 2 - p * q, d * b⟩ with hzs
  set zt : ℂ := ⟨p * c ^ 2 - q * o, d * c⟩ with hzt
  have nr : ‖zr‖ = ‖cr t r‖ * ‖cr r s‖ := nm _ _ _ _ (by rw [Nb, Nc, mul_pow, D2]; ring)
  have ns : ‖zs‖ = ‖cr s t‖ * ‖cr r s‖ := nm _ _ _ _ (by rw [Na, Nc, mul_pow, D2]; ring)
  have nt : ‖zt‖ = ‖cr s t‖ * ‖cr t r‖ := nm _ _ _ _ (by rw [Na, Nb, mul_pow, D2]; ring)
  have At := pi_sub_angle (m := cr s t) (n := cr t r) (z := zt) (mul_pos h rc)
    (by rw [cr_cr, hzt, tt, ← hq, hp', ← ho]; ring) nt
  have Ar := pi_sub_angle (m := cr t r) (n := cr r s) (z := zr) (mul_pos h ra)
    (by rw [cr_cr, hzr, rr, ← ho, hq', ← hp]; ring) nr
  have As := pi_sub_angle (m := cr s t) (n := cr r s) (z := zs) (mul_pos h rb)
    (by rw [cr_cr, hzs, ss, hp', hq', ← ho]; ring) ns
  have G := girard na nb nc
  rw [At, Ar, As] at G
  rw [G]
  have G0 := ang_nonneg (half (cr s t) ∩ half (cr t r) ∩ half (cr r s))
  rw [G] at G0
  have G1 : 0 ≤ zt.arg + zr.arg + zs.arg - π := by
    by_contra k; push Not at k
    have := div_neg_of_neg_of_pos k (by positivity : 0 < 4 * π); linarith
  -- compare arguments
  set w : ℂ := ⟨den r s t, d⟩ with hw
  have w0 : w ≠ 0 := fun k => by have := congrArg Complex.im k; simp [hw] at this; linarith
  have wn : 0 < ‖w‖ := norm_pos_iff.2 w0
  have w1 : 0 < w.arg := by
    have h0 : 0 ≤ w.arg := Complex.arg_nonneg_iff.2 h.le
    refine lt_of_le_of_ne h0 fun k => ?_
    have := (Complex.arg_eq_zero_iff.1 k.symm).2
    simp [hw] at this; linarith
  have lt_pi : ∀ z : ℂ, 0 < z.im → z.arg < π := by
    intro z hz
    refine lt_of_le_of_ne (Complex.arg_le_pi z) fun k => ?_
    have := (Complex.arg_eq_pi_iff.1 k).2; linarith
  have w2 := lt_pi w h
  have t2 := lt_pi zt (mul_pos h rc)
  have r2 := lt_pi zr (mul_pos h ra)
  have s2 := lt_pi zs (mul_pos h rb)
  have pos_of : ∀ x y z : ℝ, 0 < x → |y| ≤ x → 0 < x ^ 2 - y ^ 2 → 0 < x - y := by
    intro x y z hx hy h2
    have := le_abs_self y
    rcases lt_or_eq_of_le (this.trans hy) with k | k
    · linarith
    · rw [k] at h2; linarith
  have kk : 0 < (a * b - p) * (b * c - q) * (c * a - o) / 2 := by
    have k1 := pos_of (a * b) p 0 (by positivity) (abs_real_inner_le_norm r s)
      (by rw [mul_pow, ← Nc]; exact pow_pos (norm_pos_iff.2 nc) 2)
    have k2 := pos_of (b * c) q 0 (by positivity) (abs_real_inner_le_norm s t)
      (by rw [mul_pow, ← Na]; exact pow_pos (norm_pos_iff.2 na) 2)
    have k3 := pos_of (c * a) o 0 (by positivity) (abs_real_inner_le_norm t r)
      (by rw [mul_pow, ← Nb]; exact pow_pos (norm_pos_iff.2 nb) 2)
    positivity
  have key := alg D2
  rw [← hzr, ← hzs, ← hzt] at key
  have hw' : (⟨a * b * c + p * c + q * a + o * b, d⟩ : ℂ) = w := rfl
  rw [hw'] at key
  set κ := (a * b - p) * (b * c - q) * (c * a - o) / 2 with hκ
  have nk := congrArg norm key
  rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg kk.le] at nk
  have ex : Complex.exp ((zt.arg + zr.arg + zs.arg - π : ℝ) * Complex.I) = Complex.exp ((2 * w.arg : ℝ) * Complex.I) := by
    have e1 := Complex.norm_mul_exp_arg_mul_I zr
    have e2 := Complex.norm_mul_exp_arg_mul_I zs
    have e3 := Complex.norm_mul_exp_arg_mul_I zt
    have e4 := Complex.norm_mul_exp_arg_mul_I w
    rw [← e1, ← e2, ← e3, ← e4] at key
    have c0 : ((κ * ‖w‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : κ * ‖w‖ ^ 2 ≠ 0)
    apply mul_left_cancel₀ c0
    have l : Complex.exp ((zt.arg + zr.arg + zs.arg - π : ℝ) * Complex.I) =
        - (Complex.exp (zr.arg * Complex.I) * Complex.exp (zs.arg * Complex.I) * Complex.exp (zt.arg * Complex.I)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      have : ((zt.arg + zr.arg + zs.arg - π : ℝ) : ℂ) * Complex.I =
          (zr.arg * Complex.I + zs.arg * Complex.I + zt.arg * Complex.I) - π * Complex.I := by push_cast; ring
      rw [this, Complex.exp_sub, Complex.exp_pi_mul_I]; ring
    have m : Complex.exp ((2 * w.arg : ℝ) * Complex.I) = Complex.exp (w.arg * Complex.I) ^ 2 := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [l, m, ← nk]
    have nk' : ((‖zr‖ * ‖zs‖ * ‖zt‖ : ℝ) : ℂ) = (κ * ‖w‖ ^ 2 : ℝ) := by exact_mod_cast nk
    push_cast at nk' key ⊢
    linear_combination (-1) * key - Complex.exp (w.arg * Complex.I) ^ 2 * nk'
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 ex
  have hn' : zt.arg + zr.arg + zs.arg - π = 2 * w.arg + n * (2 * π) := by
    have := congrArg Complex.im hn
    simpa using this
  have n0 : n = 0 := by
    have l1 : (n:ℝ) < 1 := by
      by_contra k; push Not at k
      have := mul_le_mul_of_nonneg_right k (by positivity : 0 ≤ 2 * π); linarith
    have l2 : (-1:ℝ) < n := by
      by_contra k; push Not at k
      have := mul_le_mul_of_nonneg_right k (by positivity : 0 ≤ 2 * π); linarith
    have : n < 1 := by exact_mod_cast l1
    have : -1 < n := by exact_mod_cast l2
    omega
  rw [n0] at hn'
  rw [hn']; simp

/-- sets between the open and the closed cone have the same angle -/
theorem ang_between {C : Set E} {a b c : E} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h1 : half a ∩ half b ∩ half c ⊆ C) (h2 : ∀ x ∈ C, 0 ≤ ⟪a, x⟫ ∧ 0 ≤ ⟪b, x⟫ ∧ 0 ≤ ⟪c, x⟫) :
    ang C = ang (half a ∩ half b ∩ half c) := by
  refine ang_congr ?_
  have nn : ∀ {n : E}, n ≠ 0 → ∀ᵐ x : E, ⟪n, x⟫ ≠ 0 := by
    intro n hn
    have h0 := null_perp hn
    rwa [← compl_compl {x : E | ⟪n, x⟫ = 0}] at h0
  filter_upwards [nn ha, nn hb, nn hc] with x xa xb xc
  apply propext
  constructor
  · intro h
    obtain ⟨p, q, r⟩ := h2 x h
    exact ⟨⟨lt_of_le_of_ne p xa.symm, lt_of_le_of_ne q xb.symm⟩, lt_of_le_of_ne r xc.symm⟩
  · exact fun h => h1 h

/-- coordinates of x with respect to r, s, t -/
theorem coords {r s t : E} (h : det r s t ≠ 0) (x : E) :
    x = (⟪cr s t, x⟫ / det r s t) • r + (⟪cr t r, x⟫ / det r s t) • s + (⟪cr r s, x⟫ / det r s t) • t := by
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← add_div, eq_div_iff h]
  simp only [det, cr_inn]
  fin_cases i <;> simp <;> ring

theorem cr_combo (r s t : E) (α β γ : ℝ) :
    ⟪cr s t, α • r + β • s + γ • t⟫ = α * det r s t ∧ ⟪cr t r, α • r + β • s + γ • t⟫ = β * det r s t ∧
    ⟪cr r s, α • r + β • s + γ • t⟫ = γ * det r s t := by
  simp only [det, cr_inn, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- the directions between r, s and t, sides included -/
def cone3 (r s t : E) : Set E := {x | x ≠ 0 ∧ ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ x = α • r + β • s + γ • t}

/-- **Equation (1) of the paper**, for the cone over any triangle not in a plane with 0. -/
theorem solid_angle {r s t : E} (h : det r s t ≠ 0) :
    ang (cone3 r s t) = 2 * Complex.arg ⟨den r s t, |det r s t|⟩ / (4 * π) := by
  have pos : ∀ {r s t : E}, 0 < det r s t → ang (cone3 r s t) = 2 * Complex.arg ⟨den r s t, |det r s t|⟩ / (4 * π) := by
    intro r s t h
    rw [abs_of_pos h, ← triangle h]
    have nz : ∀ {x y z : E}, 0 < ⟪cr x y, z⟫ → cr x y ≠ 0 := by
      rintro x y z e z0; rw [z0, inner_zero_left] at e; exact lt_irrefl _ e
    have d1 : ⟪cr s t, r⟫ = det r s t := by rw [det, cr_inn, cr_inn]; ring
    have d2 : ⟪cr t r, s⟫ = det r s t := by rw [det, cr_inn, cr_inn]; ring
    refine ang_between (nz (d1 ▸ h)) (nz (d2 ▸ h)) (nz (z := t) h) ?_ ?_
    · rintro x ⟨⟨h1, h2⟩, h3⟩
      refine ⟨?_, _, _, _, (div_pos h1 h).le, (div_pos h2 h).le, (div_pos h3 h).le, coords h.ne' x⟩
      rintro rfl; simp [half] at h1
    · rintro _ ⟨-, α, β, γ, ha, hb, hc, rfl⟩
      obtain ⟨e1, e2, e3⟩ := cr_combo r s t α β γ
      rw [e1, e2, e3]
      exact ⟨by positivity, by positivity, by positivity⟩
  rcases lt_or_gt_of_ne h with k | k
  · have e : det r t s = - det r s t := by rw [det, det, cr_inn, cr_inn]; ring
    have c : cone3 r s t = cone3 r t s := by
      ext x; constructor <;> rintro ⟨x0, α, β, γ, ha, hb, hc, rfl⟩ <;>
        exact ⟨x0, α, γ, β, ha, hc, hb, by abel⟩
    have dd : den r t s = den r s t := by
      rw [den, den, real_inner_comm r t, real_inner_comm t s, real_inner_comm s r]; ring
    rw [c, pos (by rw [e]; linarith), dd, e, abs_neg]
  · exact pos k

/-! ### Cutting a cone into pieces -/

/-- Up to measure zero every direction lies in exactly one piece {l k is the largest}. -/
theorem partition {ι : Type} [Fintype ι] [Nonempty ι] (l : ι → E) (hl : Function.Injective l) {C : Set E}
    (hC : MeasurableSet C) : ang C = ∑ k, ang (C ∩ {x | ∀ j, j ≠ k → ⟪l j, x⟫ < ⟪l k, x⟫}) := by
  classical
  have mS : ∀ k, MeasurableSet (C ∩ {x | ∀ j, j ≠ k → ⟪l j, x⟫ < ⟪l k, x⟫}) := by
    intro k
    refine hC.inter ?_
    have : {x : E | ∀ j, j ≠ k → ⟪l j, x⟫ < ⟪l k, x⟫} = ⋂ j, ⋂ (_ : j ≠ k), {x | ⟪l j, x⟫ < ⟪l k, x⟫} := by
      ext; simp
    rw [this]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet
  have dis : ∀ k m, k ≠ m → Disjoint (C ∩ {x | ∀ j, j ≠ k → ⟪l j, x⟫ < ⟪l k, x⟫}) (C ∩ {x | ∀ j, j ≠ m → ⟪l j, x⟫ < ⟪l m, x⟫}) := by
    intro k m km
    rw [Set.disjoint_left]
    rintro x ⟨-, h1⟩ ⟨-, h2⟩
    exact lt_asymm (h1 m km.symm) (h2 k km)
  have un : ∀ s : Finset ι, ang (⋃ k ∈ s, (C ∩ {x | ∀ j, j ≠ k → ⟪l j, x⟫ < ⟪l k, x⟫})) =
      ∑ k ∈ s, ang (C ∩ {x | ∀ j, j ≠ k → ⟪l j, x⟫ < ⟪l k, x⟫}) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [ang]
    | insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Set.union_comm, ang_add (mS a), Finset.sum_insert ha, ih, add_comm]
      rw [Set.disjoint_iUnion₂_left]
      intro i hi; exact dis i a (by rintro rfl; exact ha hi)
  rw [← un]
  refine ang_congr ?_
  have : ∀ j k, ∀ᵐ x : E, j ≠ k → ⟪l j, x⟫ ≠ ⟪l k, x⟫ := by
    intro j k
    by_cases e : j = k
    · exact Eventually.of_forall fun x h => absurd e h
    · have h0 := null_perp (sub_ne_zero.2 fun h => e (hl h))
      rw [← compl_compl {x : E | ⟪l j - l k, x⟫ = 0}] at h0
      have h1 : ∀ᵐ x : E, ⟪l j - l k, x⟫ ≠ 0 := h0
      filter_upwards [h1] with x hx _ h
      exact hx (by rw [inner_sub_left, h, sub_self])
  filter_upwards [ae_all_iff.2 fun j => ae_all_iff.2 (this j)] with x hx
  apply propext
  change x ∈ C ↔ x ∈ _
  simp only [mem_iUnion, Finset.mem_univ, exists_true_left]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Finite.exists_max fun k => ⟪l k, x⟫
    exact ⟨k, h, fun j hj => lt_of_le_of_ne (hk j) (hx j k hj)⟩
  · rintro ⟨k, h, -⟩; exact h

variable {F V : Type} {inc : F → V → Prop}
namespace Realization
variable (R : Realization inc)

theorem solid_eq (q : E) (f : F) : R.solid q f = ang (R.cone q f) := rfl

theorem cone_iff' {q u : E} (hq : ∀ f, ⟪R.a f, q⟫ < R.b f) (f : F) :
    u ∈ R.cone q f ↔ 0 < ⟪R.a f, u⟫ ∧
      ∀ k, ⟪R.a k, u⟫ / (R.b k - ⟪R.a k, q⟫) ≤ ⟪R.a f, u⟫ / (R.b f - ⟪R.a f, q⟫) := by
  rw [R.cone_iff hq]
  refine and_congr_right fun _ => forall_congr' fun k => ?_
  rw [div_le_div_iff₀ (sub_pos.2 (hq k)) (sub_pos.2 (hq f))]

/-- **The solid angles at an inner point sum to 1.** -/
theorem sum_solid [Fintype F] [Finite V] {q : E} (hq : ∀ f, ⟪R.a f, q⟫ < R.b f) : ∑ f, R.solid q f = 1 := by
  set l : F → E := fun f => (R.b f - ⟪R.a f, q⟫)⁻¹ • R.a f with hl
  have lx : ∀ f x, ⟪l f, x⟫ = ⟪R.a f, x⟫ / (R.b f - ⟪R.a f, q⟫) := fun f x => by
    rw [hl]; simp only [inner_smul_left, conj_trivial]; rw [div_eq_inv_mul]
  have inj : Function.Injective l := by
    intro f g h
    by_contra ne
    obtain ⟨x, hx, hx'⟩ := R.facet f
    have := congrArg (fun z => ⟪z, x - q⟫) h
    simp only [lx, inner_sub_right] at this
    rw [hx, div_self (sub_pos.2 (hq f)).ne', eq_comm, div_eq_one_iff_eq (sub_pos.2 (hq g)).ne'] at this
    linarith [hx' g (Ne.symm ne)]
  have ne : Nonempty F := by
    by_contra c
    rw [not_nonempty_iff] at c
    obtain ⟨n, hn, -⟩ := perp 0 0
    have : n = 0 := R.recession fun f => (c.false f).elim
    rw [this, norm_zero] at hn; exact zero_ne_one hn
  rw [← ang_univ, partition l inj MeasurableSet.univ]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [solid_eq, univ_inter]
  refine ang_congr ?_
  have : ∀ j, ∀ᵐ x : E, j ≠ f → ⟪l j, x⟫ ≠ ⟪l f, x⟫ := by
    intro j
    by_cases e : j = f
    · exact Eventually.of_forall fun x h => absurd e h
    · have h0 := null_perp (sub_ne_zero.2 fun h => e (inj h))
      rw [← compl_compl {x : E | ⟪l j - l f, x⟫ = 0}] at h0
      have h1 : ∀ᵐ x : E, ⟪l j - l f, x⟫ ≠ 0 := h0
      filter_upwards [h1] with x hx _ h
      exact hx (by rw [inner_sub_left, h, sub_self])
  have z : ∀ᵐ x : E, x ≠ 0 := by simp [ae_iff]
  filter_upwards [ae_all_iff.2 this, z] with x hx x0
  apply propext
  change x ∈ R.cone q f ↔ _
  rw [R.cone_iff' hq]
  constructor
  · rintro ⟨-, h⟩ j hj
    exact lt_of_le_of_ne (by rw [lx, lx]; exact h j) (hx j hj)
  · intro h
    have h' : ∀ k, ⟪l k, x⟫ ≤ ⟪l f, x⟫ := fun k => by
      by_cases e : k = f
      · rw [e]
      · exact (h k e).le
    refine ⟨?_, fun k => by have := h' k; rwa [lx, lx] at this⟩
    by_contra c; push Not at c
    refine x0 (R.recession fun k => ?_)
    have d := sub_pos.2 (hq k)
    have := h' k
    rw [lx, lx] at this
    have k1 := div_nonpos_of_nonpos_of_nonneg c (sub_pos.2 (hq f)).le
    by_contra k2; push Not at k2
    have := div_pos k2 d; linarith

theorem sum_weight [Fintype F] [Finite V] : ∑ f, R.weight f = 1 := R.sum_solid R.centroid_inside

/-- **Symmetry**: an isometry of space that maps the solid to itself and the face f to g
fixes the centroid, and the two faces have equal weight. -/
theorem symm_weight (L : E ≃ₗᵢ[ℝ] E) (hb : L '' R.body = R.body) {f g : F} (hf : L '' R.face f = R.face g) :
    L R.centroid = R.centroid ∧ R.weight f = R.weight g := by
  have c : L R.centroid = R.centroid := by
    have e1 : ∫ x in R.body, x = L (∫ x in R.body, x) := by
      nth_rw 1 [← hb]
      have : ∫ x in R.body, L x = L (∫ x in R.body, x) :=
        L.toContinuousLinearEquiv.integral_comp_comm (μ := volume.restrict R.body) (fun x : E => x)
      rw [← this]
      exact (L.measurePreserving.setIntegral_image_emb L.toMeasurableEquiv.measurableEmbedding _ _)
    rw [centroid, setAverage_eq, map_smul, ← e1]
  refine ⟨c, ?_⟩
  rw [weight, weight, solid_eq, solid_eq, ← ang_iso L (R.cone R.centroid g)]
  congr 1
  ext u
  simp only [cone, mem_setOf_eq, mem_preimage]
  refine exists_congr fun s => and_congr_right fun _ => ?_
  rw [← hf]
  nth_rw 2 [← c]
  rw [← map_smul, ← map_add, L.injective.mem_set_image]
end Realization
end Realize
