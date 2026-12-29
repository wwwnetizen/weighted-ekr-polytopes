/-
  Proposition 4.4.
-/
import EKR.Prism
import EKR.General
import EKR.Realizations
set_option linter.all false
set_option linter.deprecated false

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Real
namespace Realize

theorem ang_union {C D O : Set E} (hO : MeasurableSet O) (hD : D =ᵐ[volume] O) (h : volume (C ∩ D) = 0) :
    ang (C ∪ D) = ang C + ang D := by
  unfold ang
  rw [inter_union_distrib_left, measureReal_union₀, add_div]
  · exact measurableSet_ball.nullMeasurableSet.inter (hO.nullMeasurableSet.congr hD.symm)
  · exact measure_mono_null (t := C ∩ D) (fun x hx => ⟨hx.1.2, hx.2.2⟩) h

theorem cone3_ae {r s t : E} (h : det r s t ≠ 0) : ∃ O, MeasurableSet O ∧ cone3 r s t =ᵐ[volume] O := by
  have pos : ∀ {r s t : E}, 0 < det r s t → ∃ O, MeasurableSet O ∧ cone3 r s t =ᵐ[volume] O := by
    intro r s t h
    refine ⟨half (cr s t) ∩ half (cr t r) ∩ half (cr r s),
      (((half_open _).inter (half_open _)).inter (half_open _)).measurableSet, ?_⟩
    have nz : ∀ {x y z : E}, 0 < ⟪cr x y, z⟫ → cr x y ≠ 0 := by
      rintro x y z e z0; rw [z0, inner_zero_left] at e; exact lt_irrefl _ e
    have d1 : ⟪cr s t, r⟫ = det r s t := by rw [det, cr_inn, cr_inn]; ring
    have d2 : ⟪cr t r, s⟫ = det r s t := by rw [det, cr_inn, cr_inn]; ring
    have nn : ∀ {n : E}, n ≠ 0 → ∀ᵐ x : E, ⟪n, x⟫ ≠ 0 := by
      intro n hn
      have h0 := null_perp hn
      rwa [← compl_compl {x : E | ⟪n, x⟫ = 0}] at h0
    filter_upwards [nn (nz (d1 ▸ h)), nn (nz (d2 ▸ h)), nn (nz (z := t) h)] with x xa xb xc
    apply propext
    constructor
    · rintro ⟨-, α, β, γ, ha, hb, hc, rfl⟩
      obtain ⟨e1, e2, e3⟩ := cr_combo r s t α β γ
      rw [e1] at xa; rw [e2] at xb; rw [e3] at xc
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp only [half, mem_setOf_eq, e1, e2, e3]
      · exact lt_of_le_of_ne (by positivity) xa.symm
      · exact lt_of_le_of_ne (by positivity) xb.symm
      · exact lt_of_le_of_ne (by positivity) xc.symm
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨?_, _, _, _, (div_pos h1 h).le, (div_pos h2 h).le, (div_pos h3 h).le, coords h.ne' x⟩
      rintro rfl; simp [half] at h1
  rcases lt_or_gt_of_ne h with k | k
  · have e : det r t s = - det r s t := by rw [det, det, cr_inn, cr_inn]; ring
    have c : cone3 r s t = cone3 r t s := by
      ext x; constructor <;> rintro ⟨x0, α, β, γ, ha, hb, hc, rfl⟩ <;>
        exact ⟨x0, α, γ, β, ha, hc, hb, by abel⟩
    rw [c]; exact pos (by rw [e]; linarith)
  · exact pos k

namespace Prism
open Realize.Ring
variable {n : ℕ} [NeZero n] {r h : ℝ} (hn : 3 ≤ n) (hr : 0 < r) (hh : 0 < h)
include hn hr hh

/-- by symmetry the centroid is 0, both bases weigh the same, and so do all sides -/
theorem symmetric : (solid hn hr hh).centroid = 0 ∧
    (∀ j k, (solid hn hr hh).weight (.inl j) = (solid hn hr hh).weight (.inl k)) ∧
    ∀ i k, (solid hn hr hh).weight (.inr i) = (solid hn hr hh).weight (.inr k) := by
  obtain ⟨t1, t2, t3⟩ := trig hn
  have cs := Real.sin_sq_add_cos_sq (2 * π / n)
  set L := rot (Real.cos (2 * π / n)) (Real.sin (2 * π / n)) 1 (by linarith) (by norm_num) with hL
  set M := rot 1 0 (-1) (by norm_num) (by norm_num) with hM
  have per : ∀ v, L (pt n r h v) = pt n r h ((Equiv.prodCongr (Equiv.refl _) (Equiv.addRight 1)) v) := by
    rintro ⟨j, i⟩
    rw [hL, rot_apply]
    ext k
    fin_cases k
    · simp only [pt, Equiv.prodCongr_apply, Prod.map, Equiv.coe_addRight, (Ring.add i 1).1, one.1, one.2]; simp; ring
    · simp only [pt, Equiv.prodCongr_apply, Prod.map, Equiv.coe_addRight, (Ring.add i 1).2, one.1, one.2]; simp; ring
    · simp [pt]
  have sw : ∀ j : Fin 2, sg (Equiv.swap 0 1 j) = - sg j := by
    intro j; rcases fin2 j with rfl | rfl <;> simp [sg]
  have per' : ∀ v, M (pt n r h v) = pt n r h ((Equiv.prodCongr (Equiv.swap 0 1) (Equiv.refl _)) v) := by
    rintro ⟨j, i⟩
    rw [hM, rot_apply]
    ext k
    fin_cases k
    · simp [pt]
    · simp [pt]
    · simp [pt, sw]
  have s1 : ∀ i : ZMod n, L (solid hn hr hh).centroid = (solid hn hr hh).centroid ∧
      (solid hn hr hh).weight (.inr i) = (solid hn hr hh).weight (.inr (i + 1)) := by
    intro i
    refine (solid hn hr hh).symm_perm L _ per (f := .inr i) (g := .inr (i + 1)) (fun x => ?_) rfl
    change ⟪nor n (.inr (i + 1)), L x⟫ = ⟪nor n (.inr i), x⟫
    rw [inn, inn, hL, rot_apply]
    simp only [nor, (Ring.add (i + 1) 1).1, (Ring.add (i + 1) 1).2, (Ring.add i 1).1, (Ring.add i 1).2, one.1, one.2]
    simp
    linear_combination ((C i + (C i * Real.cos (2 * π / n) - S i * Real.sin (2 * π / n))) * x 0 +
      (S i + (S i * Real.cos (2 * π / n) + C i * Real.sin (2 * π / n))) * x 1) * cs
  have s2 : M (solid hn hr hh).centroid = (solid hn hr hh).centroid ∧
      (solid hn hr hh).weight (.inl 0) = (solid hn hr hh).weight (.inl 1) := by
    refine (solid hn hr hh).symm_perm M _ per' (f := .inl 0) (g := .inl 1) (fun x => ?_) rfl
    change ⟪nor n (.inl 1), M x⟫ = ⟪nor n (.inl 0), x⟫
    rw [inn, inn, hM, rot_apply]; simp [nor, sg]
  refine ⟨?_, ?_, ?_⟩
  · have e1 := (s1 0).1
    have e2 := s2.1
    rw [hL, rot_apply] at e1
    rw [hM, rot_apply] at e2
    set c := (solid hn hr hh).centroid
    have a0 : Real.cos (2 * π / n) * c 0 - Real.sin (2 * π / n) * c 1 = c 0 := congrArg (fun z : E => z 0) e1
    have a1 : Real.sin (2 * π / n) * c 0 + Real.cos (2 * π / n) * c 1 = c 1 := congrArg (fun z : E => z 1) e1
    have a2 : -1 * c 2 = c 2 := congrArg (fun z : E => z 2) e2
    have k : 2 - 2 * Real.cos (2 * π / n) ≠ 0 := by linarith
    ext i
    fin_cases i
    · change c 0 = 0
      refine (mul_eq_zero.1 (?_ : (2 - 2 * Real.cos (2 * π / n)) * c 0 = 0)).resolve_left k
      linear_combination (Real.cos (2 * π / n) - 1) * a0 + Real.sin (2 * π / n) * a1 - c 0 * cs
    · change c 1 = 0
      refine (mul_eq_zero.1 (?_ : (2 - 2 * Real.cos (2 * π / n)) * c 1 = 0)).resolve_left k
      linear_combination (-Real.sin (2 * π / n)) * a0 + (Real.cos (2 * π / n) - 1) * a1 - c 1 * cs
    · change c 2 = 0; linarith
  · intro j k
    rcases fin2 j with rfl | rfl <;> rcases fin2 k with rfl | rfl <;> simp [s2.2]
  · have all : ∀ k : ℕ, (solid hn hr hh).weight (.inr (0 : ZMod n)) = (solid hn hr hh).weight (.inr (k : ZMod n)) := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [ih, (s1 _).2]; push_cast; rfl
    have all' : ∀ x : ZMod n, (solid hn hr hh).weight (.inr (0 : ZMod n)) = (solid hn hr hh).weight (.inr x) := by
      intro x; have := all x.val; rwa [ZMod.natCast_zmod_val] at this
    intro x y; rw [← all' x, ← all' y]

/-- the side i is cut by a diagonal into two triangles -/
theorem side_cone (i : ZMod n) : (solid hn hr hh).cone 0 (.inr i) =
    cone3 (pt n r h (0, i)) (pt n r h (0, i + 1)) (pt n r h (1, i + 1)) ∪
    cone3 (pt n r h (0, i)) (pt n r h (1, i + 1)) (pt n r h (1, i)) := by
  obtain ⟨t1, t2, t3⟩ := trig hn
  have V := val hn hr hh
  set b := r * (1 + Real.cos (2 * π / n)) with hb
  have b0 : 0 < b := by positivity
  have h2 : 0 < h / 2 := by positivity
  have o1 : ∀ y, off n r h (.inr y) = b := fun _ => rfl
  have eq : ∀ {f v}, inc n f v → ⟪nor n f, pt n r h v⟫ = off n r h f := fun {f v} i => (V f v).2.1 i
  have lt : ∀ {f v}, ¬ inc n f v → ⟪nor n f, pt n r h v⟫ < off n r h f := fun {f v} i =>
    lt_of_le_of_ne (V f v).1 fun e => i ((V f v).2.2 e)
  have a1 : ∀ j, inc n (.inr i) (j, i) := fun j => Or.inl rfl
  have a2 : ∀ j, inc n (.inr i) (j, i + 1) := fun j => Or.inr rfl
  have mb : ∀ v, pt n r h v ∈ (solid hn hr hh).body := fun v => (solid hn hr hh).p_mem v
  ext u
  constructor
  · rintro ⟨s, s0, hs⟩
    rw [zero_add] at hs
    obtain ⟨m1, m2⟩ := (solid hn hr hh).mem_face.1 hs
    set y := s • u with hy
    have m1 : ∀ f, ⟪nor n f, y⟫ ≤ off n r h f := m1
    have m2 : ⟪nor n (.inr i), y⟫ = b := m2
    have a3 : ¬ inc n (.inr (i + 1)) (0, i) := by
      rintro (k | k)
      · exact ne_small hn (k := 1) (by omega) (by omega) (by omega) (by push_cast; linear_combination -k)
      · exact ne_small hn (k := 2) (by omega) (by omega) (by omega) (by push_cast; linear_combination -k)
    have a5 : ¬ inc n (.inr (i - 1)) (0, i + 1) := by
      rintro (k | k)
      · exact ne_small hn (k := 2) (by omega) (by omega) (by omega) (by push_cast; linear_combination k)
      · exact ne_small hn (k := 1) (by omega) (by omega) (by omega) (by push_cast; linear_combination k)
    have a4 : inc n (.inr (i + 1)) (0, i + 1) := Or.inl rfl
    have a6 : inc n (.inr (i - 1)) (0, i) := Or.inr (by ring)
    have q1 : 0 < ⟪nor n (.inr i) - nor n (.inr (i + 1)), pt n r h (0, i)⟫ := by
      rw [inner_sub_left, eq (a1 0)]; linarith [lt a3, o1 i, o1 (i + 1)]
    have q3 : 0 < ⟪nor n (.inr i) - nor n (.inr (i - 1)), pt n r h (0, i + 1)⟫ := by
      rw [inner_sub_left, eq (a2 0)]; linarith [lt a5, o1 i, o1 (i - 1)]
    have q2 : 0 < ⟪(h / 2)⁻¹ • nor n (.inl 0) - b⁻¹ • nor n (.inr i), cen h 0⟫ := by
      rw [inner_sub_left, inner_smul_left, inner_smul_left, side_cen hn, base_cen hn, sg_sq]
      simp only [conj_trivial]
      rw [mul_zero, sub_zero, mul_one, inv_mul_cancel₀ h2.ne']; norm_num
    have ij : ∀ k, inc n (.inl 0) (0, k) := fun k => rfl
    have o2 : ∀ s, off n r h (.inl s) = h / 2 := fun _ => rfl
    obtain ⟨α, β, γ, e, e1, e2, e3⟩ := lp (A := pt n r h (0, i)) (B := cen h 0) (D := pt n r h (0, i + 1))
      q1 (by rw [inner_sub_left, side_cen hn, side_cen hn, sub_self]) (by rw [inner_sub_left, eq (a2 0), eq a4, o1, o1, sub_self])
      q2 (by rw [inner_sub_left, inner_smul_left, inner_smul_left, eq (a1 0), eq (ij i), o1, o2]
             simp only [conj_trivial]
             rw [inv_mul_cancel₀ b0.ne', inv_mul_cancel₀ h2.ne', sub_self])
      (by rw [inner_sub_left, inner_smul_left, inner_smul_left, eq (a2 0), eq (ij _), o1, o2]
          simp only [conj_trivial]
          rw [inv_mul_cancel₀ b0.ne', inv_mul_cancel₀ h2.ne', sub_self])
      q3 (by rw [inner_sub_left, eq (a1 0), eq a6, o1, o1, sub_self]) (by rw [inner_sub_left, side_cen hn, side_cen hn, sub_self]) y
    have p0 : 0 ≤ α := by
      refine coef (a := α) ?_ q1
      rw [← e1, inner_sub_left, m2]; linarith [m1 (.inr (i + 1)), o1 (i + 1)]
    have g0 : 0 ≤ γ := by
      refine coef (a := γ) ?_ q3
      rw [← e3, inner_sub_left, m2]; linarith [m1 (.inr (i - 1)), o1 (i - 1)]
    have s1 : α + γ = 1 := by
      have := m2
      rw [e] at this
      simp only [inner_add_right, inner_smul_right, eq (a1 0), eq (a2 0), side_cen hn, o1] at this
      have : (α + γ - 1) * b = 0 := by linarith
      linarith [(mul_eq_zero.1 this).resolve_right b0.ne']
    have s2 : β ≤ 0 := by
      have := m1 (.inl 0)
      rw [e] at this
      simp only [inner_add_right, inner_smul_right, eq (ij i), eq (ij _), base_cen hn, sg_sq, o2] at this
      by_contra c'; push Not at c'
      have := mul_pos c' h2
      have : (α + γ) * (h / 2) = h / 2 := by rw [s1, one_mul]
      linarith
    have s3 : -2 ≤ β := by
      have := m1 (.inl 1)
      rw [e] at this
      have k1 : ∀ k, ⟪nor n (.inl 1), pt n r h (0, k)⟫ = -(h / 2) := fun k => by rw [base_val hn]; simp [sg]
      have k2 : ⟪nor n (.inl 1), cen h 0⟫ = -(h / 2) := by rw [base_cen hn]; simp [sg]
      simp only [inner_add_right, inner_smul_right, k1, k2, o2] at this
      by_contra c'; push Not at c'
      have := mul_lt_mul_of_pos_right c' h2
      have : (α + γ) * (h / 2) = h / 2 := by rw [s1, one_mul]
      linarith
    have low : ∀ k, pt n r h (1, k) = pt n r h (0, k) - (2:ℝ) • cen h 0 := by
      intro k; ext i; fin_cases i <;> simp [pt, cen, sg]; ring
    have u0 : u ≠ 0 := by
      rintro rfl
      rw [hy, smul_zero, inner_zero_right] at m2; linarith
    have back : ∀ {A B D : E} {x1 x2 x3 : ℝ}, 0 ≤ x1 → 0 ≤ x2 → 0 ≤ x3 → y = x1 • A + x2 • B + x3 • D → u ∈ cone3 A B D := by
      intro A B D x1 x2 x3 h1 h2 h3 e
      refine ⟨u0, s⁻¹ * x1, s⁻¹ * x2, s⁻¹ * x3, by positivity, by positivity, by positivity, ?_⟩
      rw [← inv_smul_smul₀ s0.ne' u, ← hy, e]; module
    rcases le_total 0 (γ + β / 2) with k | k
    · left
      refine back p0 k (by linarith : 0 ≤ -β / 2) ?_
      rw [e, low]; module
    · right
      refine back (by linarith : 0 ≤ 1 + β / 2) g0 (by linarith : 0 ≤ α - (1 + β / 2)) ?_
      rw [e, low, low]
      have : α = 1 - γ := by linarith
      rw [this]; module
  · have fwd : ∀ {A B D : Fin 2 × ZMod n}, inc n (.inr i) A → inc n (.inr i) B → inc n (.inr i) D →
        cone3 (pt n r h A) (pt n r h B) (pt n r h D) ⊆ (solid hn hr hh).cone 0 (.inr i) := by
      rintro A B D iA iB iD u ⟨u0, α, β, γ, a, b', c, rfl⟩
      have p : 0 < α + β + γ := by
        refine lt_of_le_of_ne (by positivity) fun h => u0 ?_
        have : α = 0 ∧ β = 0 ∧ γ = 0 := ⟨by linarith, by linarith, by linarith⟩
        rw [this.1, this.2.1, this.2.2]; simp
      refine ⟨(α + β + γ)⁻¹, by positivity, ?_⟩
      rw [zero_add]
      refine (solid hn hr hh).mem_face.2 ⟨fun g => ?_, ?_⟩
      · change ⟪nor n g, _⟫ ≤ off n r h g
        rw [inner_smul_right, inv_mul_le_iff₀ p]
        simp only [inner_add_right, inner_smul_right]
        have := mul_le_mul_of_nonneg_left (V g A).1 a
        have := mul_le_mul_of_nonneg_left (V g B).1 b'
        have := mul_le_mul_of_nonneg_left (V g D).1 c
        linarith
      · change ⟪nor n (.inr i), _⟫ = off n r h (.inr i)
        rw [inner_smul_right, inv_mul_eq_iff_eq_mul₀ p.ne']
        simp only [inner_add_right, inner_smul_right, eq iA, eq iB, eq iD]; ring
    rintro (hu | hu)
    · exact fwd (a1 0) (a2 0) (a2 1) hu
    · exact fwd (a1 0) (a2 1) (a1 1) hu

/-- the weight of a side, first form -/
theorem side_weight (i : ZMod n) : (solid hn hr hh).weight (.inr i) =
    Complex.arg ⟨2 * r ^ 2 * √(r ^ 2 + h ^ 2 / 4) * (1 + Real.cos (2 * π / n)), h * r ^ 2 * Real.sin (2 * π / n)⟩ / π := by
  obtain ⟨t1, t2, t3⟩ := trig hn
  set L := √(r ^ 2 + h ^ 2 / 4) with hL
  have L2 : L ^ 2 = r ^ 2 + h ^ 2 / 4 := Real.sq_sqrt (by positivity)
  have ip : ∀ v w : Fin 2 × ZMod n, ⟪pt n r h v, pt n r h w⟫ = r ^ 2 * C (w.2 - v.2) + h ^ 2 / 4 * (sg v.1 * sg w.1) := by
    intro v w; rw [inn, (Ring.sub w.2 v.2).1]; simp [pt]; ring
  have nm : ∀ v, ‖pt n r h v‖ = L := by
    intro v
    rw [hL, eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (norm_nonneg _), ← _root_.sq, ← real_inner_self_eq_norm_sq, ip,
      sub_self, Ring.zero.1, sg_sq]; ring
  have s01 : sg 0 * sg 1 = -1 ∧ sg 1 * sg 0 = -1 ∧ sg 0 * sg 0 = 1 ∧ sg 1 * sg 1 = 1 := by simp [sg]
  have c1 : C (i + 1 - i) = Real.cos (2 * π / n) := by rw [show i + 1 - i = 1 by ring, one.1]
  have c2 : C (i - (i + 1)) = Real.cos (2 * π / n) := by rw [show i - (i + 1) = -1 by ring, (Ring.neg _).1, one.1]
  have c0 : ∀ k : ZMod n, C (k - k) = 1 := fun k => by rw [sub_self, Ring.zero.1]
  have sn : S (i + 1) * C i - C (i + 1) * S i = Real.sin (2 * π / n) := by
    rw [← (Ring.sub (i + 1) i).2, show i + 1 - i = 1 by ring, one.2]
  have d1 : den (pt n r h (0, i)) (pt n r h (0, i + 1)) (pt n r h (1, i + 1)) = 2 * r ^ 2 * L * (1 + Real.cos (2 * π / n)) := by
    rw [den, nm, nm, nm, ip, ip, ip]; simp only [c0, c1, c2, s01]; linear_combination L * L2
  have d2 : den (pt n r h (0, i)) (pt n r h (1, i + 1)) (pt n r h (1, i)) = 2 * r ^ 2 * L * (1 + Real.cos (2 * π / n)) := by
    rw [den, nm, nm, nm, ip, ip, ip]; simp only [c0, c1, c2, s01]; linear_combination L * L2
  have e1 : det (pt n r h (0, i)) (pt n r h (0, i + 1)) (pt n r h (1, i + 1)) = -(h * r ^ 2 * Real.sin (2 * π / n)) := by
    rw [det, cr_inn, ← sn]; simp [pt, sg]; ring
  have e2 : det (pt n r h (0, i)) (pt n r h (1, i + 1)) (pt n r h (1, i)) = -(h * r ^ 2 * Real.sin (2 * π / n)) := by
    rw [det, cr_inn, ← sn]; simp [pt, sg]; ring
  have p : 0 < h * r ^ 2 * Real.sin (2 * π / n) := by positivity
  have n1 : det (pt n r h (0, i)) (pt n r h (0, i + 1)) (pt n r h (1, i + 1)) ≠ 0 := by rw [e1]; linarith
  have n2 : det (pt n r h (0, i)) (pt n r h (1, i + 1)) (pt n r h (1, i)) ≠ 0 := by rw [e2]; linarith
  obtain ⟨O, mO, hO⟩ := cone3_ae n2
  have nul : volume (cone3 (pt n r h (0, i)) (pt n r h (0, i + 1)) (pt n r h (1, i + 1)) ∩
      cone3 (pt n r h (0, i)) (pt n r h (1, i + 1)) (pt n r h (1, i))) = 0 := by
    have k1 : ⟪cr (pt n r h (0, i)) (pt n r h (1, i + 1)), pt n r h (1, i)⟫ = -(h * r ^ 2 * Real.sin (2 * π / n)) := e2
    have k2 : ⟪cr (pt n r h (0, i)) (pt n r h (1, i + 1)), pt n r h (0, i + 1)⟫ = h * r ^ 2 * Real.sin (2 * π / n) := by
      rw [← neg_neg (h * r ^ 2 * Real.sin (2 * π / n)), ← e1, det, cr_inn, cr_inn]; ring
    have k3 : ⟪cr (pt n r h (0, i)) (pt n r h (1, i + 1)), pt n r h (0, i)⟫ = 0 := by rw [cr_inn]; ring
    have k4 : ⟪cr (pt n r h (0, i)) (pt n r h (1, i + 1)), pt n r h (1, i + 1)⟫ = 0 := by rw [cr_inn]; ring
    refine measure_mono_null (t := {x | ⟪cr (pt n r h (0, i)) (pt n r h (1, i + 1)), x⟫ = 0}) ?_
      (null_perp fun z => by rw [z, inner_zero_left] at k2; linarith)
    rintro x ⟨⟨-, α, β, γ, a, b, c, rfl⟩, -, α', β', γ', a', b', c', e⟩
    have u1 := congrArg (fun z => ⟪cr (pt n r h (0, i)) (pt n r h (1, i + 1)), z⟫) e
    simp only [mem_setOf_eq, inner_add_right, inner_smul_right, k1, k2, k3, k4] at u1 ⊢
    have := mul_nonneg b p.le
    have := mul_nonneg c' p.le
    linarith
  rw [Realization.weight, (symmetric hn hr hh).1, Realization.solid_eq, side_cone hn hr hh, ang_union mO hO nul,
    solid_angle n1, solid_angle n2, d1, d2, e1, e2, abs_neg, abs_of_pos p]
  have := Real.pi_pos
  field_simp; ring

/-- **Proposition 4.4**, the weights: ℓ = arcsin(h sin(π/n) / √(h² + 4ρ²)) / π, b = (1 - nℓ)/2,
where ρ = r cos(π/n) is the inradius. -/
theorem weights {ρ : ℝ} (hρ : ρ = r * Real.cos (π / n)) (i : ZMod n) (j : Fin 2) :
    (solid hn hr hh).weight (.inr i) = Real.arcsin (h * Real.sin (π / n) / √(h ^ 2 + 4 * ρ ^ 2)) / π ∧
    (solid hn hr hh).weight (.inl j) = (1 - n * (solid hn hr hh).weight (.inr i)) / 2 := by
  obtain ⟨t1, t2, t3⟩ := trig hn
  constructor
  · have n0 : (3:ℝ) ≤ n := by exact_mod_cast hn
    have pp := Real.pi_pos
    have a0 : 0 < π / n := by positivity
    have a1 : π / n < π / 2 := div_lt_div_of_pos_left pp (by norm_num) (by linarith)
    have s0 := Real.sin_pos_of_pos_of_lt_pi a0 (by linarith)
    have c0 := Real.cos_pos_of_mem_Ioo (x := π / n) ⟨by linarith, a1⟩
    have cs := Real.sin_sq_add_cos_sq (π / n)
    have f1 : Real.cos (2 * π / n) = 2 * Real.cos (π / n) ^ 2 - 1 := by rw [mul_div_assoc, Real.cos_two_mul]
    have f2 : Real.sin (2 * π / n) = 2 * Real.sin (π / n) * Real.cos (π / n) := by rw [mul_div_assoc, Real.sin_two_mul]
    set c := Real.cos (π / n)
    set s := Real.sin (π / n)
    set L := √(r ^ 2 + h ^ 2 / 4) with hL
    have L2 : L ^ 2 = r ^ 2 + h ^ 2 / 4 := Real.sq_sqrt (by positivity)
    have L0 : 0 < L := Real.sqrt_pos.2 (by positivity)
    set K := √(h ^ 2 + 4 * ρ ^ 2) with hK
    have K2 : K ^ 2 = h ^ 2 + 4 * ρ ^ 2 := Real.sq_sqrt (by positivity)
    have K0 : 0 < K := Real.sqrt_pos.2 (by positivity)
    rw [side_weight hn hr hh, f1, f2, Complex.arg_of_re_nonneg (by change 0 ≤ 2 * r ^ 2 * L * (1 + (2 * c ^ 2 - 1)); have : 0 < 1 + (2 * c ^ 2 - 1) := by nlinarith
                                                                   positivity)]
    congr 2
    have nr : ‖(⟨2 * r ^ 2 * L * (1 + (2 * c ^ 2 - 1)), h * r ^ 2 * (2 * s * c)⟩ : ℂ)‖ = 2 * r ^ 2 * c * K := by
      rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_iff_mul_self_eq (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (by positivity)]
      rw [hρ] at K2
      linear_combination (-(4 * r ^ 4 * c ^ 2)) * K2 + 16 * r ^ 4 * c ^ 4 * L2 + 4 * r ^ 4 * c ^ 2 * h ^ 2 * cs
    change h * r ^ 2 * (2 * s * c) / ‖_‖ = _
    rw [nr]; field_simp
  · have sum := (solid hn hr hh).sum_weight
    obtain ⟨-, e1, e2⟩ := symmetric hn hr hh
    rw [Fintype.sum_sum_type, Finset.sum_congr rfl fun k _ => e1 k j, Finset.sum_congr rfl fun k _ => e2 k i,
      Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, ZMod.card] at sum
    simp only [Fintype.card_fin, nsmul_eq_mul] at sum
    push_cast at sum; linarith

/-- **Proposition 4.4 for n ≥ 4**: all stars are optimal, with weight 1/2 - (n-4)ℓ/2. -/
theorem big (h4 : 4 ≤ n) (v : Fin 2 × ZMod n) : Optimal (inc n) (solid hn hr hh).weight (Realize.star (inc n) v) ∧
    wt (solid hn hr hh).weight (Realize.star (inc n) v) = 1 / 2 - (n - 4) * (solid hn hr hh).weight (.inr 0) / 2 := by
  have p := (solid hn hr hh).weight_pos
  obtain ⟨-, e1, e2⟩ := symmetric hn hr hh
  have val : ∀ v, wt (solid hn hr hh).weight (Realize.star (inc n) v) = 1 / 2 - (n - 4) * (solid hn hr hh).weight (.inr 0) / 2 := by
    rintro ⟨j, k⟩
    have st : Realize.star (inc n) (j, k) = {.inl j, .inr (k - 1), .inr k} := by
      have := General.prism_star (n := n) j (k - 1)
      rw [sub_add_cancel] at this
      exact this
    have ne : (k - 1 : ZMod n) ≠ k := fun e => ne_small hn (k := 1) (by omega) (by omega) (by omega) (by push_cast; linear_combination -e)
    rw [st, wt, Finset.sum_insert (by simp), Finset.sum_insert (by simpa using ne), Finset.sum_singleton, e2 (k - 1) 0, e2 k 0,
      (weights hn hr hh rfl 0 j).2]; ring
  refine ⟨⟨star_intersecting v, fun B hB => ?_⟩, val v⟩
  obtain ⟨A, hA⟩ := Realization.exists_optimal (inc := inc n) (solid hn hr hh).weight
  obtain ⟨w, hw⟩ := General.prism_optimal h4 p (A := A) hA
  have hw : A = Realize.star (inc n) w := hw
  rw [val v, ← val w, ← hw]; exact hA.2 B hB
end Prism

theorem Prism.three_facts : ∀ i k : ZMod 3, ∃ v, Prism.inc 3 (.inr i) v ∧ Prism.inc 3 (.inr k) v := by decide
theorem Prism.base_facts : ∀ (j : Fin 2) (i : ZMod 3), ∃ v, Prism.inc 3 (.inl j) v ∧ Prism.inc 3 (.inr i) v := by decide
theorem Prism.no_two : ∀ j k : Fin 2, (∃ v, Prism.inc 3 (.inl j) v ∧ Prism.inc 3 (.inl k) v) → j = k := by decide
theorem Prism.star_three : ∀ (j : Fin 2) (k : ZMod 3), Realize.star (Prism.inc 3) (j, k) = {.inl j, .inr (k - 1), .inr k} := by decide
theorem Prism.ne_three : ∀ k : ZMod 3, k - 1 ≠ k := by decide

/-- **Proposition 4.4 for n = 3**: exactly two optimal families, a base with all three sides. They
weigh 1/2 + 3ℓ/2, and every star weighs 1/2 + ℓ/2. -/
theorem Prism.small {r h : ℝ} (hr : 0 < r) (hh : 0 < h) :
    (∀ A, Optimal (Prism.inc 3) (Prism.solid (n := 3) le_rfl hr hh).weight A ↔ ∃ j, A = Finset.disjSum {j} Finset.univ) ∧
    (∀ j, wt (Prism.solid (n := 3) le_rfl hr hh).weight (Finset.disjSum {j} Finset.univ) =
      1 / 2 + 3 * (Prism.solid (n := 3) le_rfl hr hh).weight (.inr 0) / 2) ∧
    ∀ v, wt (Prism.solid (n := 3) le_rfl hr hh).weight (Realize.star (Prism.inc 3) v) =
      1 / 2 + (Prism.solid (n := 3) le_rfl hr hh).weight (.inr 0) / 2 := by
  classical
  set R := Prism.solid (n := 3) le_rfl hr hh
  have p := R.weight_pos
  obtain ⟨-, e1, e2⟩ := Prism.symmetric (n := 3) le_rfl hr hh
  have w := fun j => (Prism.weights (n := 3) le_rfl hr hh rfl 0 j).2
  have val : ∀ j, wt R.weight (Finset.disjSum {j} Finset.univ) = 1 / 2 + 3 * R.weight (.inr 0) / 2 := by
    intro j
    rw [wt, Finset.sum_disjSum, Finset.sum_singleton, Finset.sum_congr rfl fun k _ => e2 k 0, Finset.sum_const,
      Finset.card_univ, ZMod.card, w j]
    push_cast; ring
  have int : ∀ j, Intersecting (Prism.inc 3) (Finset.disjSum {j} Finset.univ) := by
    intro j f hf g hg
    rcases f with a | a <;> rcases g with b | b
    · have ha : a = j := by simpa using hf
      have hb : b = j := by simpa using hg
      rw [ha, hb]; exact ⟨(j, 0), rfl, rfl⟩
    · exact Prism.base_facts _ _
    · obtain ⟨v, x, y⟩ := Prism.base_facts b a; exact ⟨v, y, x⟩
    · exact Prism.three_facts _ _
  have sub : ∀ B, Intersecting (Prism.inc 3) B → ∃ j, B ⊆ Finset.disjSum {j} Finset.univ := by
    intro B hB
    by_cases c : ∃ j, Sum.inl j ∈ B
    · obtain ⟨j, hj⟩ := c
      refine ⟨j, fun f hf => ?_⟩
      rcases f with a | a
      · have := Prism.no_two a j (hB _ hf _ hj); simp [this]
      · simp
    · refine ⟨0, fun f hf => ?_⟩
      rcases f with a | a
      · exact absurd ⟨a, hf⟩ c
      · simp
  refine ⟨fun A => ⟨fun hA => ?_, ?_⟩, val, ?_⟩
  · obtain ⟨j, hj⟩ := sub A hA.1
    refine ⟨j, ?_⟩
    by_contra ne
    obtain ⟨f, f1, f2⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hj, ne⟩)
    have := Finset.sum_lt_sum_of_subset (f := R.weight) hj f1 f2 (p f) (fun g _ _ => (p g).le)
    have := hA.2 _ (int j)
    unfold wt at this; linarith
  · rintro ⟨j, rfl⟩
    refine ⟨int j, fun B hB => ?_⟩
    obtain ⟨k, hk⟩ := sub B hB
    rw [val, ← val k]; exact wt_mono (fun f => (p f).le) hk
  · rintro ⟨j, k⟩
    rw [Prism.star_three, wt, Finset.sum_insert (by simp), Finset.sum_insert (by simpa using Prism.ne_three k), Finset.sum_singleton,
      e2 (k - 1) 0, e2 k 0, w j]; push_cast; ring
end Realize
