/-
  The area formula used in Lemma 6.1.
-/
import EKR.PrismWeights
import EKR.Heavier
set_option linter.all false
set_option linter.deprecated false

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Real
namespace Realize.Regular
open Realize.Ring Realize.Prism
variable {n : ℕ} [NeZero n] {r d : ℝ}

/-- corner i of a regular n-gon of circumradius r in the plane at distance d from 0 -/
noncomputable def v (n : ℕ) [NeZero n] (r d : ℝ) (i : ZMod n) : E := !₂[r * C i, r * S i, d]
/-- the directions in which the polygon is seen from 0 -/
def seen (n : ℕ) [NeZero n] (r d : ℝ) : Set E := {x | x ≠ 0 ∧ ∃ c : ZMod n → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • v n r d i}

theorem v_eq (i : ZMod n) : v n r d i = pt n r (2 * d) (0, i) := by
  ext k; fin_cases k <;> simp [v, pt, sg]

theorem w_v (hn : 3 ≤ n) (i k : ZMod n) : ⟪nor n (.inr i), v n r d k⟫ = r * (C (k - i) + C (k - i - 1)) := by
  rw [v_eq, side_val hn]

theorem closed_seen : MeasurableSet (seen n r d) := by
  have : seen n r d = {x | x ≠ 0} ∩ (fun c : ZMod n → ℝ => ∑ i, c i • v n r d i) '' {c | ∀ i, 0 ≤ c i} := by
    ext x; constructor
    · rintro ⟨h, c, hc, rfl⟩; exact ⟨h, c, hc, rfl⟩
    · rintro ⟨h, c, hc, rfl⟩; exact ⟨h, c, hc, rfl⟩
  rw [this]
  refine (isOpen_compl_singleton.measurableSet).inter ?_
  have cont : Continuous fun c : ZMod n → ℝ => ∑ i, c i • v n r d i := by fun_prop
  have cl : IsClosed {c : ZMod n → ℝ | ∀ i, 0 ≤ c i} := by
    rw [setOf_forall]; exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  -- a countable union of compact sets
  have : (fun c : ZMod n → ℝ => ∑ i, c i • v n r d i) '' {c | ∀ i, 0 ≤ c i} =
      ⋃ N : ℕ, (fun c : ZMod n → ℝ => ∑ i, c i • v n r d i) '' ({c | ∀ i, 0 ≤ c i} ∩ Metric.closedBall 0 N) := by
    rw [← image_iUnion, ← inter_iUnion, Metric.iUnion_closedBall_nat, inter_univ]
  rw [this]
  exact MeasurableSet.iUnion fun N => (((isCompact_closedBall _ _).inter_left cl).image cont).measurableSet

/-- the angle comparison behind the area formula -/
theorem angle_eq {c s L d r : ℝ} (hc : 0 < c) (hs : 0 < s) (cs : s ^ 2 + c ^ 2 = 1) (hd : 0 < d) (hr : 0 < r)
    (hL : 0 < L) (L2 : L ^ 2 = r ^ 2 + d ^ 2) {θ : ℝ} (h1 : Real.cos θ = c) (h2 : Real.sin θ = s) (t0 : 0 < θ) (t1 : θ < π / 2) :
    Complex.arg ⟨2 * d * (r ^ 2 * c ^ 2 + d ^ 2 + d * L), 2 * d * (r ^ 2 * s * c)⟩ =
      θ - Real.arccos (c / √((d ^ 2 + r ^ 2 * c ^ 2) / L ^ 2)) := by
  have pp := Real.pi_pos
  set M := √(d ^ 2 + r ^ 2 * c ^ 2) with hM
  have M2 : M ^ 2 = d ^ 2 + r ^ 2 * c ^ 2 := Real.sq_sqrt (by positivity)
  have M0 : 0 < M := Real.sqrt_pos.2 (by positivity)
  have k : c / √((d ^ 2 + r ^ 2 * c ^ 2) / L ^ 2) = c * L / M := by
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq hL.le, ← hM]; field_simp
  rw [k]
  set φ := Real.arccos (c * L / M) with hφ
  have le : c * L / M ≤ 1 := by
    rw [div_le_one M0]
    refine abs_le_of_sq_le_sq' ?_ M0.le |>.2
    rw [mul_pow, L2, M2]; nlinarith [mul_pos (pow_pos hd 2) (pow_pos hs 2)]
  have cφ : Real.cos φ = c * L / M := Real.cos_arccos (by have : 0 ≤ c * L / M := by positivity
                                                          linarith) le
  have sφ : Real.sin φ = d * s / M := by
    rw [hφ, Real.sin_arccos, show 1 - (c * L / M) ^ 2 = (d * s / M) ^ 2 by
      field_simp; rw [M2, L2]; linear_combination (-(d ^ 2)) * cs, Real.sqrt_sq (by positivity)]
  have φ0 : 0 ≤ φ := Real.arccos_nonneg _
  have φ1 : φ ≤ π / 2 := Real.arccos_le_pi_div_two.2 (by positivity)
  have e : (⟨2 * d * (r ^ 2 * c ^ 2 + d ^ 2 + d * L), 2 * d * (r ^ 2 * s * c)⟩ : ℂ) =
      ((2 * d * (L + d) * M : ℝ) : ℂ) * (Complex.cos ((θ - φ : ℝ) : ℂ) + Complex.sin ((θ - φ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_sub, Real.sin_sub, h1, h2, cφ, sφ]
    have r2 : r ^ 2 = L ^ 2 - d ^ 2 := by linarith
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      field_simp; rw [r2]; linear_combination (-(2 * d * M * d * (L + d))) * cs
    · simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      field_simp; rw [r2]; ring
  rw [e]
  exact Complex.arg_mul_cos_add_sin_mul_I (by positivity) ⟨by linarith, by linarith⟩

/-- **The area formula used in Lemma 6.1**: a regular n-gon whose centre lies perpendicularly
below 0 is seen under the solid angle `Heavier.weight k n`, where k = cos(s/2) and s is the
angle between two neighbouring corners. -/
theorem area (hn : 3 ≤ n) (hr : 0 < r) (hd : 0 < d) :
    ang (seen n r d) = Heavier.weight (Real.cos (InnerProductGeometry.angle (v n r d 0) (v n r d 1) / 2)) n := by
  obtain ⟨t1, t2, t3⟩ := trig hn
  have pp := Real.pi_pos
  have n0 : (3:ℝ) ≤ n := by exact_mod_cast hn
  set b := r * (1 + Real.cos (2 * π / n)) with hb
  have b0 : 0 < b := by positivity
  have hD : 0 < 2 * d := by positivity
  have V := val (n := n) hn hr hD
  have o1 : ∀ y : ZMod n, off n r (2 * d) (.inr y) = b := fun _ => rfl
  have le : ∀ i k, ⟪nor n (.inr i), v n r d k⟫ ≤ b := fun i k => by rw [v_eq]; exact (V (.inr i) (0, k)).1
  have eq : ∀ {i k : ZMod n}, (k = i ∨ k = i + 1) → ⟪nor n (.inr i), v n r d k⟫ = b := fun {i k} h => by
    rw [v_eq]; exact (V (.inr i) (0, k)).2.1 h
  have lt : ∀ {i k : ZMod n}, ¬ (k = i ∨ k = i + 1) → ⟪nor n (.inr i), v n r d k⟫ < b := fun {i k} h =>
    lt_of_le_of_ne (le i k) fun e => h ((V (.inr i) (0, k)).2.2 (by rw [← v_eq]; exact e))
  have both : ∀ {i j : ZMod n}, j ≠ i → ¬ ((i = j ∨ i = j + 1) ∧ (i + 1 = j ∨ i + 1 = j + 1)) := by
    rintro i j hj ⟨g1, g3⟩
    rcases g3 with k | k
    · rcases g1 with l | l
      · exact ne_small hn (k := 1) (by omega) (by omega) (by omega) (by push_cast; linear_combination k - l)
      · exact ne_small hn (k := 2) (by omega) (by omega) (by omega) (by push_cast; linear_combination k - l)
    · exact hj (add_right_cancel k).symm
  set o : E := !₂[0, 0, d] with ho
  have wo : ∀ i, ⟪nor n (.inr i), o⟫ = 0 := fun i => by rw [inn]; simp [nor, ho]
  have o_mean : o = ∑ i : ZMod n, (n : ℝ)⁻¹ • v n r d i := by
    -- the centre of the polygon is the mean of the corners
    have shift : ∀ g : ZMod n → ℝ, ∑ c, g (c + 1) = ∑ c, g c := fun g =>
      Fintype.sum_equiv (Equiv.addRight 1) _ _ fun c => rfl
    have e1 := shift C
    have e2 := shift S
    simp only [fun c : ZMod n => (Ring.add c 1).1, fun c : ZMod n => (Ring.add c 1).2, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.sum_mul, one.1, one.2] at e1 e2
    have cs := Real.sin_sq_add_cos_sq (2 * π / n)
    have k : 2 - 2 * Real.cos (2 * π / n) ≠ 0 := by linarith
    have X : ∑ c : ZMod n, C c = 0 := by
      refine (mul_eq_zero.1 (?_ : (2 - 2 * Real.cos (2 * π / n)) * ∑ c : ZMod n, C c = 0)).resolve_left k
      linear_combination (Real.cos (2 * π / n) - 1) * e1 + Real.sin (2 * π / n) * e2 - (∑ c : ZMod n, C c) * cs
    have Y : ∑ c : ZMod n, S c = 0 := by
      refine (mul_eq_zero.1 (?_ : (2 - 2 * Real.cos (2 * π / n)) * ∑ c : ZMod n, S c = 0)).resolve_left k
      linear_combination (-Real.sin (2 * π / n)) * e1 + (Real.cos (2 * π / n) - 1) * e2 - (∑ c : ZMod n, S c) * cs
    have N0 : (0:ℝ) < n := by linarith
    have ap : ∀ i : Fin 3, (∑ c : ZMod n, (n : ℝ)⁻¹ • v n r d c) i = (n : ℝ)⁻¹ * ∑ c : ZMod n, v n r d c i := by
      intro i
      have := map_sum (EuclideanSpace.proj (𝕜 := ℝ) i) (fun c : ZMod n => (n : ℝ)⁻¹ • v n r d c) Finset.univ
      simp only [PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum] at this
      exact this
    ext i
    rw [ap]
    fin_cases i
    · have : ∑ c : ZMod n, v n r d c 0 = r * ∑ c : ZMod n, C c := by rw [Finset.mul_sum]; rfl
      simp only [Fin.zero_eta, this, X]; simp [ho]
    · have : ∑ c : ZMod n, v n r d c 1 = r * ∑ c : ZMod n, S c := by rw [Finset.mul_sum]; rfl
      simp only [Fin.mk_one, this, Y]; simp [ho]
    · have : ∑ c : ZMod n, v n r d c 2 = n * d := by
        change ∑ _c : ZMod n, d = _
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ZMod.card]
      simp only [Fin.reduceFinMk, this]
      rw [inv_mul_cancel_left₀ N0.ne']; rfl
  -- lengths and products
  set θ := π / n with hθ
  have a0 : 0 < θ := by positivity
  have a1 : θ < π / 2 := div_lt_div_of_pos_left pp (by norm_num) (by linarith)
  have s0 := Real.sin_pos_of_pos_of_lt_pi a0 (by linarith)
  have c0 := Real.cos_pos_of_mem_Ioo (x := θ) ⟨by linarith, a1⟩
  have cs := Real.sin_sq_add_cos_sq θ
  have f1 : Real.cos (2 * π / n) = 2 * Real.cos θ ^ 2 - 1 := by rw [mul_div_assoc, Real.cos_two_mul]
  have f2 : Real.sin (2 * π / n) = 2 * Real.sin θ * Real.cos θ := by rw [mul_div_assoc, Real.sin_two_mul]
  set L := √(r ^ 2 + d ^ 2) with hL
  have L2 : L ^ 2 = r ^ 2 + d ^ 2 := Real.sq_sqrt (by positivity)
  have L0 : 0 < L := Real.sqrt_pos.2 (by positivity)
  have ip : ∀ i k : ZMod n, ⟪v n r d i, v n r d k⟫ = r ^ 2 * C (k - i) + d ^ 2 := by
    intro i k; rw [inn, (Ring.sub k i).1]; simp [v]; ring
  have nm : ∀ i, ‖v n r d i‖ = L := by
    intro i
    rw [hL, eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (norm_nonneg _), ← _root_.sq, ← real_inner_self_eq_norm_sq, ip,
      sub_self, Ring.zero.1]; ring
  have no : ‖o‖ = d := by
    rw [← Real.sqrt_sq hd.le, eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (norm_nonneg _), ← _root_.sq, ← real_inner_self_eq_norm_sq, inn]
    simp [ho]; ring
  have ov : ∀ i, ⟪o, v n r d i⟫ = d ^ 2 ∧ ⟪v n r d i, o⟫ = d ^ 2 := fun i => by
    rw [inn, inn]; simp [ho, v]; ring
  have c1 : ∀ i : ZMod n, C (i + 1 - i) = Real.cos (2 * π / n) := fun i => by rw [show i + 1 - i = 1 by ring, one.1]
  have sn : ∀ i : ZMod n, S (i + 1) * C i - C (i + 1) * S i = Real.sin (2 * π / n) := fun i => by
    rw [← (Ring.sub (i + 1) i).2, show i + 1 - i = 1 by ring, one.2]
  have de : ∀ i, det o (v n r d i) (v n r d (i + 1)) = 2 * d * (r ^ 2 * Real.sin θ * Real.cos θ) := by
    intro i
    have : det o (v n r d i) (v n r d (i + 1)) = d * r ^ 2 * (S (i + 1) * C i - C (i + 1) * S i) := by
      rw [det, cr_inn]; simp [v, ho]; ring
    rw [this, sn, f2]; ring
  have dp : 0 < 2 * d * (r ^ 2 * Real.sin θ * Real.cos θ) := by positivity
  have dn : ∀ i, den o (v n r d i) (v n r d (i + 1)) = 2 * d * (r ^ 2 * Real.cos θ ^ 2 + d ^ 2 + d * L) := by
    intro i
    rw [den, no, nm, nm, (ov _).1, ip, (ov _).2, c1, f1]; linear_combination d * L2
  -- cut into n triangles around the centre
  have inj : Function.Injective fun i : ZMod n => nor n (.inr i) := by
    intro i j h
    by_contra ne
    have e1 := congrArg (fun z => ⟪z, v n r d i⟫) h
    have e2 := congrArg (fun z => ⟪z, v n r d (i + 1)⟫) h
    simp only [eq (Or.inl rfl : i = i ∨ i = i + 1), eq (Or.inr rfl : i + 1 = i ∨ i + 1 = i + 1)] at e1 e2
    refine both (i := i) (j := j) (Ne.symm ne) ⟨?_, ?_⟩
    · by_contra c; exact (lt c).ne e1.symm
    · by_contra c; exact (lt c).ne e2.symm
  have piece : ∀ i : ZMod n, ang (seen n r d ∩ {x | ∀ j, j ≠ i → ⟪nor n (.inr j), x⟫ < ⟪nor n (.inr i), x⟫}) =
      2 * Complex.arg ⟨2 * d * (r ^ 2 * Real.cos θ ^ 2 + d ^ 2 + d * L), 2 * d * (r ^ 2 * Real.sin θ * Real.cos θ)⟩ / (4 * π) := by
    intro i
    have D : 0 < det o (v n r d i) (v n r d (i + 1)) := by rw [de]; exact dp
    rw [← dn i, ← de i, ← triangle D]
    have d1 : ⟪cr (v n r d i) (v n r d (i + 1)), o⟫ = det o (v n r d i) (v n r d (i + 1)) := by rw [det, cr_inn, cr_inn]; ring
    have d2 : ⟪cr (v n r d (i + 1)) o, v n r d i⟫ = det o (v n r d i) (v n r d (i + 1)) := by rw [det, cr_inn, cr_inn]; ring
    have nz : ∀ {x y z : E}, 0 < ⟪cr x y, z⟫ → cr x y ≠ 0 := by
      rintro x y z e z0; rw [z0, inner_zero_left] at e; exact lt_irrefl _ e
    refine ang_between (nz (d1 ▸ D)) (nz (d2 ▸ D)) (nz (z := v n r d (i + 1)) D) ?_ ?_
    · rintro x ⟨⟨h1, h2⟩, h3⟩
      have g1 := div_pos h1 D; have g2 := div_pos h2 D; have g3 := div_pos h3 D
      have ex := coords D.ne' x
      set α := ⟪cr (v n r d i) (v n r d (i + 1)), x⟫ / det o (v n r d i) (v n r d (i + 1))
      set β := ⟪cr (v n r d (i + 1)) o, x⟫ / det o (v n r d i) (v n r d (i + 1))
      set γ := ⟪cr o (v n r d i), x⟫ / det o (v n r d i) (v n r d (i + 1))
      refine ⟨⟨?_, fun k => α * (n : ℝ)⁻¹ + (if k = i then β else 0) + (if k = i + 1 then γ else 0), fun k => ?_, ?_⟩, fun j hj => ?_⟩
      · rintro rfl; simp [half] at h1
      · have : 0 ≤ α * (n:ℝ)⁻¹ := by positivity
        dsimp only
        split_ifs <;> linarith
      · nth_rw 1 [ex]
        nth_rw 1 [o_mean]
        simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
          mul_smul, ← Finset.smul_sum]
      · rw [ex]
        simp only [inner_add_right, inner_smul_right, wo, mul_zero, zero_add, eq (Or.inl rfl : i = i ∨ i = i + 1),
          eq (Or.inr rfl : i + 1 = i ∨ i + 1 = i + 1)]
        have l1 := mul_le_mul_of_nonneg_left (le j i) g2.le
        have l2 := mul_le_mul_of_nonneg_left (le j (i + 1)) g3.le
        by_cases a : i = j ∨ i = j + 1
        · have := mul_lt_mul_of_pos_left (lt fun c => both hj ⟨a, c⟩) g3; linarith
        · have := mul_lt_mul_of_pos_left (lt a) g2; linarith
    · rintro x ⟨⟨-, c, hc, hx⟩, hm⟩
      have a3 : ¬ (i = i + 1 ∨ i = i + 1 + 1) := by
        rintro (k | k)
        · exact ne_small hn (k := 1) (by omega) (by omega) (by omega) (by push_cast; linear_combination -k)
        · exact ne_small hn (k := 2) (by omega) (by omega) (by omega) (by push_cast; linear_combination -k)
      have a5 : ¬ (i + 1 = i - 1 ∨ i + 1 = i - 1 + 1) := by
        rintro (k | k)
        · exact ne_small hn (k := 2) (by omega) (by omega) (by omega) (by push_cast; linear_combination k)
        · exact ne_small hn (k := 1) (by omega) (by omega) (by omega) (by push_cast; linear_combination k)
      have q1 : 0 < ⟪nor n (.inr i) - nor n (.inr (i + 1)), v n r d i⟫ := by
        rw [inner_sub_left, eq (Or.inl rfl)]; linarith [lt a3]
      have q3 : 0 < ⟪nor n (.inr i) - nor n (.inr (i - 1)), v n r d (i + 1)⟫ := by
        rw [inner_sub_left, eq (Or.inr rfl)]; linarith [lt a5]
      have ev : ∀ k, ⟪(!₂[0, 0, 1] : E), v n r d k⟫ = d := fun k => by rw [inn]; simp [v]
      have eo : ⟪(!₂[0, 0, 1] : E), o⟫ = d := by rw [inn]; simp [ho]
      have q2 : 0 < ⟪b • (!₂[0, 0, 1] : E) - d • nor n (.inr i), o⟫ := by
        rw [inner_sub_left, inner_smul_left, inner_smul_left, wo, eo]; simp only [conj_trivial]
        rw [mul_zero, sub_zero]; positivity
      have l2v : ∀ k, ⟪b • (!₂[0, 0, 1] : E) - d • nor n (.inr i), v n r d k⟫ = d * (b - ⟪nor n (.inr i), v n r d k⟫) := by
        intro k; rw [inner_sub_left, inner_smul_left, inner_smul_left, ev]; simp only [conj_trivial]; ring
      obtain ⟨α, β, γ, e, e1, e2, e3⟩ := lp (A := v n r d i) (B := o) (D := v n r d (i + 1))
        q1 (by rw [inner_sub_left, wo, wo, sub_self]) (by rw [inner_sub_left, eq (Or.inr rfl), eq (Or.inl rfl), sub_self])
        q2 (by rw [l2v, eq (Or.inl rfl), sub_self, mul_zero]) (by rw [l2v, eq (Or.inr rfl), sub_self, mul_zero])
        q3 (by rw [inner_sub_left, eq (Or.inl rfl), eq (Or.inr (by ring)), sub_self]) (by rw [inner_sub_left, wo, wo, sub_self]) x
      have i1 : i + 1 ≠ i := fun k => ne_small hn (k := 1) (by omega) (by omega) (by omega) (by push_cast; linear_combination k)
      have i2 : i - 1 ≠ i := fun k => ne_small hn (k := 1) (by omega) (by omega) (by omega) (by push_cast; linear_combination -k)
      have p1 : 0 ≤ α := by
        refine coef (a := α) ?_ q1
        rw [← e1, inner_sub_left]; linarith [hm _ i1]
      have p3 : 0 ≤ γ := by
        refine coef (a := γ) ?_ q3
        rw [← e3, inner_sub_left]; linarith [hm _ i2]
      have p2 : 0 ≤ β := by
        refine coef (a := β) ?_ q2
        rw [← e2, hx, inner_sum]
        refine Finset.sum_nonneg fun k _ => ?_
        rw [inner_smul_right, l2v]
        exact mul_nonneg (hc k) (mul_nonneg hd.le (by linarith [le i k]))
      have ex : x = β • o + α • v n r d i + γ • v n r d (i + 1) := by rw [e]; abel
      obtain ⟨k1, k2, k3⟩ := cr_combo o (v n r d i) (v n r d (i + 1)) β α γ
      rw [ex, k1, k2, k3]
      exact ⟨by positivity, by positivity, by positivity⟩
  rw [partition (fun i : ZMod n => nor n (.inr i)) inj closed_seen, Finset.sum_congr rfl fun i _ => piece i,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have ca : Real.cos (InnerProductGeometry.angle (v n r d 0) (v n r d 1)) = (r ^ 2 * Real.cos (2 * π / n) + d ^ 2) / L ^ 2 := by
    rw [InnerProductGeometry.cos_angle, nm, nm, ip, sub_zero, one.1]; ring
  have kk : Real.cos (InnerProductGeometry.angle (v n r d 0) (v n r d 1) / 2) = √((d ^ 2 + r ^ 2 * Real.cos θ ^ 2) / L ^ 2) := by
    rw [Real.cos_half (by linarith [InnerProductGeometry.angle_nonneg (v n r d 0) (v n r d 1)]) (InnerProductGeometry.angle_le_pi _ _), ca, f1]
    congr 1; field_simp; linear_combination L2
  rw [kk, Heavier.weight, ← hθ]
  have := angle_eq c0 s0 cs hd hr L0 L2 rfl rfl a0 a1
  rw [this, hθ]
  field_simp
end Realize.Regular
