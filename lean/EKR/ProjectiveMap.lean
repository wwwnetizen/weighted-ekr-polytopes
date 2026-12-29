/-
  The projective map that moves the centroid.
-/
import Mathlib
set_option linter.all false
set_option linter.deprecated false

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace Realize
abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A lower bound: if 1+⟪ξ,·⟫ is positive on K and equals ε ≤ 1 at a point of K then the
integral of (1+⟪ξ,x⟫)^(-4) is at least vol K / (ε (1+M)^4). -/
theorem lower {K : Set E} (hK : IsCompact K) (hc : Convex ℝ K) {ξ x₀ : E} (hx₀ : x₀ ∈ K)
    (pos : ∀ x ∈ K, 0 < 1 + ⟪ξ, x⟫) {M : ℝ} (hM : ∀ x ∈ K, ⟪ξ, x - x₀⟫ ≤ M)
    (hε : 1 + ⟪ξ, x₀⟫ ≤ 1) :
    volume.real K ≤ (1 + ⟪ξ, x₀⟫) * (1 + M) ^ 4 * ∫ x in K, ((1 + ⟪ξ, x⟫) ^ 4)⁻¹ := by
  set ε := 1 + ⟪ξ, x₀⟫ with hεd
  have e0 : 0 < ε := pos _ hx₀
  have M0 : 0 ≤ M := by simpa using hM _ hx₀
  have cont : ContinuousOn (fun x : E => ((1 + ⟪ξ, x⟫) ^ 4)⁻¹) K :=
    ContinuousOn.inv₀ (by fun_prop) fun x hx => pow_ne_zero _ (pos x hx).ne'
  have int := cont.integrableOn_compact (μ := volume) hK
  set S := AffineMap.homothety x₀ ε '' K with hS
  have SK : S ⊆ K := by
    rintro _ ⟨x, hx, rfl⟩
    rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
    have := hc hx hx₀ e0.le (sub_nonneg.2 hε) (by ring)
    convert this using 1
    module
  have Sm : IsCompact S := hK.image (AffineMap.homothety_continuous x₀ ε)
  have vS : volume.real S = ε ^ 3 * volume.real K := by
    rw [hS, measureReal_def, Measure.addHaar_image_homothety, ENNReal.toReal_mul, measureReal_def,
      ENNReal.toReal_ofReal (abs_nonneg _)]
    simp [abs_of_pos e0]
  have h1 : volume.real S * ((ε * (1 + M)) ^ 4)⁻¹ ≤ ∫ x in S, ((1 + ⟪ξ, x⟫) ^ 4)⁻¹ := by
    have : ∫ _ in S, ((ε * (1 + M)) ^ 4)⁻¹ = volume.real S * ((ε * (1 + M)) ^ 4)⁻¹ := by
      simp
    rw [← this]
    refine setIntegral_mono_on (by simp [Sm.measure_lt_top]) (int.mono_set SK) Sm.measurableSet ?_
    rintro y ⟨x, hx, rfl⟩
    have p1 := pos _ (SK ⟨x, hx, rfl⟩)
    refine inv_anti₀ (pow_pos p1 4) (pow_le_pow_left₀ p1.le ?_ 4)
    rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, inner_add_right, inner_smul_right]
    nlinarith [hM x hx]
  have h2 : ∫ x in S, ((1 + ⟪ξ, x⟫) ^ 4)⁻¹ ≤ ∫ x in K, ((1 + ⟪ξ, x⟫) ^ 4)⁻¹ :=
    setIntegral_mono_set int
      ((ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall fun x _ => by positivity))
      (HasSubset.Subset.eventuallyLE SK)
  have h3 := h1.trans h2
  rw [vS] at h3
  have q : 0 < 1 + M := by linarith
  calc volume.real K = ε * (1 + M) ^ 4 * (ε ^ 3 * volume.real K * ((ε * (1 + M)) ^ 4)⁻¹) := by
        field_simp
    _ ≤ _ := by gcongr

/-- For a convex body K with 0 inside there is ξ with 1+⟪ξ,x⟫ > 0 on K for which the
integral of (1+⟪ξ,x⟫)^(-5) x over K vanishes. -/
theorem exists_xi {K : Set E} (hK : IsCompact K) (hc : Convex ℝ K) (h0 : (0:E) ∈ interior K) :
    ∃ ξ : E, (∀ x ∈ K, 0 < 1 + ⟪ξ, x⟫) ∧ ∫ x in K, ((1 + ⟪ξ, x⟫) ^ 5)⁻¹ • x = 0 := by
  obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 isOpen_interior _ h0
  have hr' : Metric.ball (0:E) r ⊆ K := hr.trans interior_subset
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  have z0 : (0:E) ∈ K := interior_subset h0
  have C0 : 0 ≤ C := by simpa using hC 0 z0
  have V0 : 0 < volume.real K := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds _ (mem_interior_iff_mem_nhds.1 h0)).ne'
      hK.measure_lt_top.ne
  -- ξ is bounded
  have bd : ∀ ξ : E, (∀ x ∈ K, 0 ≤ 1 + ⟪ξ, x⟫) → ‖ξ‖ ≤ 2 / r := by
    intro ξ h
    by_cases e : ξ = 0
    · subst e; simp; positivity
    have n0 : 0 < ‖ξ‖ := norm_pos_iff.2 e
    have := h (-(r / 2 / ‖ξ‖) • ξ) (hr' (by
      rw [mem_ball_zero_iff, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
      field_simp; linarith))
    rw [inner_smul_right, real_inner_self_eq_norm_sq] at this
    rw [le_div_iff₀ r0]
    field_simp at this
    linarith
  set M := 2 / r * (2 * C) with hMd
  have M0 : 0 ≤ M := by positivity
  set δ := ((1 + M) ^ 4)⁻¹ with hδ
  have δ0 : 0 < δ := by positivity
  have δ1 : δ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  set G : E → ℝ := fun ξ => ∫ x in K, ((1 + ⟪ξ, x⟫) ^ 4)⁻¹ with hG
  have G0 : G 0 = volume.real K := by simp [hG]
  set D : Set E := {ξ | ∀ x ∈ K, δ ≤ 1 + ⟪ξ, x⟫} with hD
  have far : ∀ ξ, (∀ x ∈ K, 0 < 1 + ⟪ξ, x⟫) → ξ ∉ D → G 0 < G ξ := by
    intro ξ h h'
    simp only [hD, mem_setOf_eq, not_forall, not_le] at h'
    obtain ⟨x, hx, hx'⟩ := h'
    have := lower hK hc hx h (M := M) (fun y hy => by
      calc ⟪ξ, y - x⟫ ≤ ‖ξ‖ * ‖y - x‖ := real_inner_le_norm _ _
        _ ≤ 2 / r * (2 * C) := by
          gcongr
          · exact bd ξ fun x hx => (h x hx).le
          · exact (norm_sub_le _ _).trans (by linarith [hC y hy, hC x hx])) (hx'.le.trans δ1)
    rw [G0]
    have Gp : 0 < G ξ := by
      by_contra c
      push Not at c
      have : (1 + ⟪ξ, x⟫) * (1 + M) ^ 4 * G ξ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by have := h x hx; positivity) c
      linarith
    have : (1 + ⟪ξ, x⟫) * (1 + M) ^ 4 < 1 := by
      calc _ < δ * (1 + M) ^ 4 := by gcongr
        _ = 1 := inv_mul_cancel₀ (by positivity)
    nlinarith
  have Dc : IsCompact D := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have : D = ⋂ x ∈ K, {ξ : E | δ ≤ 1 + ⟪ξ, x⟫} := by ext; simp [hD]
      rw [this]
      exact isClosed_biInter fun x _ => isClosed_le (by fun_prop) (by fun_prop)
    · exact (Metric.isBounded_closedBall (x := (0:E)) (r := 2 / r)).subset fun ξ h => by
        rw [mem_closedBall_zero_iff]
        exact bd ξ fun x hx => δ0.le.trans (h x hx)
  have Gc : ContinuousOn G D := by
    refine continuousOn_of_dominated (bound := fun _ => (δ ^ 4)⁻¹) ?_ ?_ (continuousOn_const.integrableOn_compact hK) ?_
    · intro ξ _
      exact (Measurable.aestronglyMeasurable (by fun_prop))
    · intro ξ hξ
      refine (ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall fun x hx => ?_)
      have := hξ x hx
      have p : 0 < 1 + ⟪ξ, x⟫ := δ0.trans_le this
      rw [Real.norm_of_nonneg (by positivity)]
      gcongr
    · refine (ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall fun x hx => ?_)
      exact ContinuousOn.inv₀ (by fun_prop) fun ξ hξ => pow_ne_zero _ (δ0.trans_le (hξ x hx)).ne'
  have zD : (0:E) ∈ D := fun x _ => by simpa using δ1
  obtain ⟨ξ, hξ, hmin⟩ := Dc.exists_isMinOn ⟨0, zD⟩ Gc
  have hpos : ∀ x ∈ K, 0 < 1 + ⟪ξ, x⟫ := fun x hx => δ0.trans_le (hξ x hx)
  refine ⟨ξ, hpos, ?_⟩
  have glob : ∀ η, (∀ x ∈ K, 0 < 1 + ⟪η, x⟫) → G ξ ≤ G η := by
    intro η h
    by_cases c : η ∈ D
    · exact hmin c
    · exact (hmin zD).trans (far η h c).le
  have intg : IntegrableOn (fun x : E => ((1 + ⟪ξ, x⟫) ^ 5)⁻¹ • x) K volume :=
    ContinuousOn.integrableOn_compact hK
      (ContinuousOn.smul (ContinuousOn.inv₀ (by fun_prop) fun x hx => pow_ne_zero _ (hpos x hx).ne')
        continuousOn_id)
  refine ext_inner_left ℝ fun h => ?_
  rw [inner_zero_right, ← integral_inner intg]
  -- derivative in direction h
  set s₀ := δ / 2 / (‖h‖ * C + 1) with hs
  have hC1 : 0 < ‖h‖ * C + 1 := by positivity
  have s0 : 0 < s₀ := by positivity
  have near : ∀ s ∈ Metric.ball (0:ℝ) s₀, ∀ x ∈ K, δ / 2 ≤ 1 + ⟪ξ + s • h, x⟫ := by
    intro s hs' x hx
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hs'
    have a1 : |⟪h, x⟫| ≤ ‖h‖ * C := (abs_real_inner_le_norm _ _).trans (by gcongr; exact hC x hx)
    have a2 : |s * ⟪h, x⟫| ≤ δ / 2 := by
      rw [abs_mul]
      calc |s| * |⟪h, x⟫| ≤ s₀ * (‖h‖ * C + 1) := by gcongr; linarith
        _ = δ / 2 := by rw [hs]; field_simp
    rw [inner_add_left, inner_smul_left]
    have := hξ x hx
    have := (abs_le.1 a2).1
    simp only [conj_trivial]
    linarith
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict K) (𝕜 := ℝ)
    (F := fun s x => ((1 + ⟪ξ + s • h, x⟫) ^ 4)⁻¹)
    (F' := fun s x => -4 * (((1 + ⟪ξ + s • h, x⟫) ^ 5)⁻¹ * ⟪h, x⟫)) (x₀ := (0:ℝ))
    (s := Metric.ball 0 s₀) (bound := fun _ => 4 * (((δ / 2) ^ 5)⁻¹ * (‖h‖ * C)))
    (Metric.ball_mem_nhds _ s0)
    (Eventually.of_forall fun s => Measurable.aestronglyMeasurable (by fun_prop))
    (by
      have : ContinuousOn (fun x : E => ((1 + ⟪ξ + (0:ℝ) • h, x⟫) ^ 4)⁻¹) K :=
        ContinuousOn.inv₀ (by fun_prop) fun x hx => pow_ne_zero _ (by
          have := hpos x hx; simp only [zero_smul, add_zero]; exact this.ne')
      exact this.integrableOn_compact hK)
    (Measurable.aestronglyMeasurable (by fun_prop))
    ((ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall fun x hx s hs' => by
      have a := near s hs' x hx
      have p : 0 < 1 + ⟪ξ + s • h, x⟫ := by linarith
      have a1 : |⟪h, x⟫| ≤ ‖h‖ * C := (abs_real_inner_le_norm _ _).trans (by gcongr; exact hC x hx)
      rw [norm_mul, norm_mul, Real.norm_eq_abs ⟪h, x⟫, Real.norm_of_nonneg (by positivity : 0 ≤ ((1 + ⟪ξ + s • h, x⟫) ^ 5)⁻¹)]
      have : ‖(-4:ℝ)‖ = 4 := by norm_num
      rw [this]
      gcongr))
    (continuousOn_const.integrableOn_compact hK)
    ((ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall fun x hx s hs' => by
      have a := near s hs' x hx
      have p : 0 < 1 + ⟪ξ + s • h, x⟫ := by linarith
      have d1 : HasDerivAt (fun s : ℝ => 1 + ⟪ξ + s • h, x⟫) ⟪h, x⟫ s := by
        have : (fun s : ℝ => 1 + ⟪ξ + s • h, x⟫) = fun s => (1 + ⟪ξ, x⟫) + s * ⟪h, x⟫ := by
          ext s; rw [inner_add_left, inner_smul_left]; simp; ring
        rw [this]
        simpa using ((hasDerivAt_id s).mul_const ⟪h, x⟫).const_add (1 + ⟪ξ, x⟫)
      convert (d1.pow 4).inv (pow_ne_zero 4 p.ne') using 1
      simp only [Pi.pow_apply]
      field_simp
      norm_num <;> ring))
  have lm : IsLocalMin (fun s : ℝ => ∫ x in K, ((1 + ⟪ξ + s • h, x⟫) ^ 4)⁻¹) 0 := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) s0] with s hs'
    have := glob (ξ + s • h) fun x hx => by have := near s hs' x hx; linarith
    simpa [hG] using this
  have := lm.hasDerivAt_eq_zero key.2
  rw [integral_const_mul] at this
  simp only [zero_smul, add_zero] at this
  simp only [inner_smul_right]
  linarith
end Realize
