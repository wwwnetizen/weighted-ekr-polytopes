/-
  Lemma: in a uniform polyhedron, a face with more sides is heavier.

  Project the solid from its centre to the unit sphere. All edges become arcs of
  the same length s; put k = cos (s/2), so 0 < k < 1. A face with n sides becomes a
  regular spherical n-gon with exterior angle  2 * arccos (cos (π/n) / k)  and area
  2π - n * (exterior angle).  Its weight is that area divided by 4π.
  Lean takes this area formula as the definition of `weight`.
-/
import Mathlib

open Real Set

namespace Heavier

/-- Weight of a face with `n` sides. -/
noncomputable def weight (k : ℝ) (n : ℕ) : ℝ :=
  (2 * π - n * (2 * arccos (cos (π / n) / k))) / (4 * π)

/-- Half of the exterior angle, as a function of x = π/n. -/
noncomputable def g (k x : ℝ) : ℝ := arccos (cos x / k)

/-- The key step: g x / x is strictly increasing while cos x < k. -/
theorem ratio_lt {k x y : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hx : 0 < x) (hxy : x < y)
    (hy : y < π / 2) (hcos : cos x < k) : g k x / x < g k y / y := by
  have key : ∀ t ∈ Icc x y, 0 < cos t ∧ cos t < k := by
    rintro t ⟨h1, h2⟩
    refine ⟨cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩, lt_of_le_of_lt ?_ hcos⟩
    exact cos_le_cos_of_nonneg_of_le_pi hx.le (by linarith [pi_pos]) h1
  have quot : ∀ t ∈ Icc x y, 0 < cos t / k ∧ cos t / k < 1 := fun t ht =>
    ⟨div_pos (key t ht).1 hk0, (div_lt_one hk0).2 (key t ht).2⟩
  have der : ∀ t ∈ Icc x y, HasDerivAt (fun s => g k s / s)
      ((-(1 / √(1 - (cos t / k) ^ 2)) * (-sin t / k) * t - g k t * 1) / t ^ 2) t := by
    intro t ht
    have q := quot t ht
    have h1 : HasDerivAt (fun s => cos s / k) (-sin t / k) t :=
      (hasDerivAt_cos t).div_const k
    have h2 := (hasDerivAt_arccos (by linarith : cos t / k ≠ -1) q.2.ne).comp t h1
    exact h2.div (hasDerivAt_id t) (by linarith [ht.1] : t ≠ 0)
  have mono : StrictMonoOn (fun s => g k s / s) (Icc x y) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc x y)
    · exact fun t ht => (der t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht' : t ∈ Icc x y := Ioo_subset_Icc_self ht
      have q := quot t ht'
      have c := key t ht'
      have t0 : 0 < t := by linarith [ht.1]
      have t2 : t < π / 2 := by linarith [ht.2]
      rw [(der t ht').deriv]
      -- 0 < g < t
      have g0 : 0 < g k t := arccos_pos.2 q.2
      have glt : g k t < t := by
        have h : cos t < cos t / k := by
          rw [lt_div_iff₀ hk0]; nlinarith [c.1]
        have := arccos_lt_arccos (by linarith : (-1:ℝ) ≤ cos t) h q.2.le
        rwa [arccos_cos t0.le (by linarith [pi_pos])] at this
      have sg : sin (g k t) = √(1 - (cos t / k) ^ 2) := sin_arccos _
      have sg0 : 0 < sin (g k t) := sin_pos_of_pos_of_lt_pi g0 (by linarith [pi_pos])
      have slt : sin (g k t) < sin t :=
        sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) t2.le glt
      rw [← sg]
      apply div_pos _ (by positivity)
      have e : -(1 / sin (g k t)) * (-sin t / k) * t - g k t * 1
          = (sin t * t - k * (g k t * sin (g k t))) / (k * sin (g k t)) := by
        field_simp
      rw [e]
      apply div_pos _ (by positivity)
      have a1 : g k t * sin (g k t) < t * sin t :=
        mul_lt_mul'' glt slt g0.le sg0.le
      have a2 : 0 < g k t * sin (g k t) := by positivity
      nlinarith
  exact mono (left_mem_Icc.2 hxy.le) (right_mem_Icc.2 hxy.le) hxy

/-- **More sides, more weight.** The condition `cos (π/n) < k` says that the larger
face does not pass through the centre of the solid. -/
theorem more_sides_heavier {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {m n : ℕ}
    (hm : 3 ≤ m) (hmn : m < n) (hn : cos (π / n) < k) : weight k m < weight k n := by
  have m0 : (3:ℝ) ≤ m := by exact_mod_cast hm
  have mn : (m:ℝ) < n := by exact_mod_cast hmn
  have n0 : (0:ℝ) < n := by linarith
  have pp := pi_pos
  have r := ratio_lt (x := π / n) (y := π / m) hk0 hk1 (by positivity)
    (div_lt_div_of_pos_left pp (by linarith) mn)
    (div_lt_div_of_pos_left pp (by norm_num) (by linarith)) hn
  have e : ∀ j : ℝ, 0 < j → g k (π / j) / (π / j) = j * g k (π / j) / π := by
    intro j hj; field_simp
  rw [e n n0, e m (by linarith), div_lt_div_iff_of_pos_right pp] at r
  unfold weight
  apply div_lt_div_of_pos_right _ (by positivity)
  unfold g at r
  linarith

end Heavier

