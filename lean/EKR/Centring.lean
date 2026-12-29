/-
  Lemmas 8.2 and 8.5: centring a section, and the bound for the centroid of a convex body.
-/
import EKR.PrismExtra
set_option linter.all false
set_option linter.deprecated false

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Real Pointwise
namespace Realize

/-- As `exists_xi`, but with ξ in a given subspace W; then the integral is perpendicular to W. -/
theorem exists_xi_in (W : Submodule ℝ E) {K : Set E} (hK : IsCompact K) (hc : Convex ℝ K) (h0 : (0:E) ∈ interior K) :
    ∃ ξ ∈ W, (∀ x ∈ K, 0 < 1 + ⟪ξ, x⟫) ∧ ∀ w ∈ W, ⟪w, ∫ x in K, ((1 + ⟪ξ, x⟫) ^ 5)⁻¹ • x⟫ = 0 := by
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
  set D : Set E := {ξ | ξ ∈ W ∧ ∀ x ∈ K, δ ≤ 1 + ⟪ξ, x⟫} with hD
  have far : ∀ ξ ∈ W, (∀ x ∈ K, 0 < 1 + ⟪ξ, x⟫) → ξ ∉ D → G 0 < G ξ := by
    intro ξ hW h h'
    simp only [hD, mem_setOf_eq, hW, true_and, not_forall, not_le] at h'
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
    · have : D = (W : Set E) ∩ ⋂ x ∈ K, {ξ : E | δ ≤ 1 + ⟪ξ, x⟫} := by ext; simp [hD]
      rw [this]
      exact W.closed_of_finiteDimensional.inter <| isClosed_biInter fun x _ => isClosed_le (by fun_prop) (by fun_prop)
    · exact (Metric.isBounded_closedBall (x := (0:E)) (r := 2 / r)).subset fun ξ h => by
        rw [mem_closedBall_zero_iff]
        exact bd ξ fun x hx => δ0.le.trans (h.2 x hx)
  have Gc : ContinuousOn G D := by
    refine continuousOn_of_dominated (bound := fun _ => (δ ^ 4)⁻¹) ?_ ?_ (continuousOn_const.integrableOn_compact hK) ?_
    · intro ξ _
      exact (Measurable.aestronglyMeasurable (by fun_prop))
    · intro ξ hξ
      refine (ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall fun x hx => ?_)
      have := hξ.2 x hx
      have p : 0 < 1 + ⟪ξ, x⟫ := δ0.trans_le this
      rw [Real.norm_of_nonneg (by positivity)]
      gcongr
    · refine (ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall fun x hx => ?_)
      exact ContinuousOn.inv₀ (by fun_prop) fun ξ hξ => pow_ne_zero _ (δ0.trans_le (hξ.2 x hx)).ne'
  have zD : (0:E) ∈ D := ⟨W.zero_mem, fun x _ => by simpa using δ1⟩
  obtain ⟨ξ, ⟨ξW, hξ⟩, hmin⟩ := Dc.exists_isMinOn ⟨0, zD⟩ Gc
  have hpos : ∀ x ∈ K, 0 < 1 + ⟪ξ, x⟫ := fun x hx => δ0.trans_le (hξ x hx)
  refine ⟨ξ, ξW, hpos, ?_⟩
  have glob : ∀ η ∈ W, (∀ x ∈ K, 0 < 1 + ⟪η, x⟫) → G ξ ≤ G η := by
    intro η ηW h
    by_cases c : η ∈ D
    · exact hmin c
    · exact (hmin zD).trans (far η ηW h c).le
  have intg : IntegrableOn (fun x : E => ((1 + ⟪ξ, x⟫) ^ 5)⁻¹ • x) K volume :=
    ContinuousOn.integrableOn_compact hK
      (ContinuousOn.smul (ContinuousOn.inv₀ (by fun_prop) fun x hx => pow_ne_zero _ (hpos x hx).ne')
        continuousOn_id)
  intro h hW
  rw [← integral_inner intg]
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
    have := glob (ξ + s • h) (W.add_mem ξW (W.smul_mem s hW)) fun x hx => by have := near s hs' x hx; linarith
    simpa [hG] using this
  have := lm.hasDerivAt_eq_zero key.2
  rw [integral_const_mul] at this
  simp only [zero_smul, add_zero] at this
  simp only [inner_smul_right]
  linarith

namespace Realization
variable {F V : Type} {inc : F → V → Prop} (R : Realization inc)

/-- the projective map x ↦ q + (x - q) / (1 + t(⟪n, x⟫ - h)); in coordinates with origin q in the plane
⟪n, x⟫ = h this is (x,y,z) ↦ (x,y,z) / (1 + tz) -/
noncomputable def Phi (n q : E) (h t : ℝ) (x : E) : E := q + (1 + t * (⟪n, x⟫ - h))⁻¹ • (x - q)

/-- **Lemma 8.2 (centring a section).** If a realization R has vertices strictly on both sides of the plane
⟪n, x⟫ = h, then some projective map Φ with positive denominator on R gives a realization of the same
type, fixes the plane pointwise and keeps each side of it on R, and the image has its centroid in the plane. -/
theorem centre_section [Finite F] [Finite V] {n : E} {h : ℝ} (above : ∃ v, h < ⟪n, R.p v⟫) (below : ∃ v, ⟪n, R.p v⟫ < h) :
    ∃ (q : E) (t : ℝ) (R' : Realization inc), ⟪n, q⟫ = h ∧ (∀ x ∈ R.body, 0 < 1 + t * (⟪n, x⟫ - h)) ∧
      (∀ v, R'.p v = Phi n q h t (R.p v)) ∧ R'.body = Phi n q h t '' R.body ∧
      (∀ x, ⟪n, x⟫ = h → Phi n q h t x = x) ∧
      (∀ x ∈ R.body, (h < ⟪n, Phi n q h t x⟫ ↔ h < ⟪n, x⟫) ∧ (⟪n, Phi n q h t x⟫ < h ↔ ⟪n, x⟫ < h)) ∧
      ⟪n, R'.centroid⟫ = h := by
  -- an inner point of R in the plane
  have mix : ∀ (x₀ : E) (v : V), (∀ f, ⟪R.a f, x₀⟫ < R.b f) → ∀ s : ℝ, 0 < s → s ≤ 1 →
      ∀ f, ⟪R.a f, s • x₀ + (1 - s) • R.p v⟫ < R.b f := by
    intro x₀ v hx s s0 s1 f
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    have := mul_lt_mul_of_pos_left (hx f) s0
    have := mul_le_mul_of_nonneg_left (R.le_b f v) (sub_nonneg.2 s1)
    linarith
  obtain ⟨q, hq, qh⟩ : ∃ q, (∀ f, ⟪R.a f, q⟫ < R.b f) ∧ ⟪n, q⟫ = h := by
    obtain ⟨x₀, hx⟩ := R.inside
    have go : ∀ v, (⟪n, x₀⟫ < h ∧ h < ⟪n, R.p v⟫) ∨ (h < ⟪n, x₀⟫ ∧ ⟪n, R.p v⟫ < h) →
        ∃ q, (∀ f, ⟪R.a f, q⟫ < R.b f) ∧ ⟪n, q⟫ = h := by
      intro v c
      have d : ⟪n, R.p v⟫ - ⟪n, x₀⟫ ≠ 0 := by rcases c with c | c <;> intro z <;> linarith [c.1, c.2]
      refine ⟨_, mix x₀ v hx ((⟪n, R.p v⟫ - h) / (⟪n, R.p v⟫ - ⟪n, x₀⟫)) ?_ ?_, ?_⟩
      · rcases c with c | c
        · exact div_pos (by linarith) (by linarith)
        · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
      · rcases c with c | c
        · rw [div_le_one (by linarith)]; linarith
        · rw [div_le_one_of_neg (by linarith)]; linarith
      · rw [inner_add_right, inner_smul_right, inner_smul_right]; field_simp; ring
    rcases lt_trichotomy ⟪n, x₀⟫ h with c | c | c
    · obtain ⟨v, hv⟩ := above; exact go v (Or.inl ⟨c, hv⟩)
    · exact ⟨x₀, hx, c⟩
    · obtain ⟨v, hv⟩ := below; exact go v (Or.inr ⟨c, hv⟩)
  -- move q to the origin and choose the map on the line through n
  set S := R.shift q with hS
  have hb : ∀ f, 0 < S.b f := fun f => sub_pos.2 (hq f)
  obtain ⟨ξ, ξW, hξ, h0⟩ := exists_xi_in (ℝ ∙ n) S.compact S.convex (S.mem_interior fun f => by simpa using hb f)
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 ξW
  have h0 := h0 n (Submodule.mem_span_singleton_self n)
  set T := S.projective hb hξ with hT
  have den : ∀ x, 1 + ⟪t • n, -q + x⟫ = 1 + t * (⟪n, x⟫ - h) := by
    intro x; rw [inner_smul_left, inner_add_right, inner_neg_right, qh]; simp only [conj_trivial]; ring
  have ph : ∀ x, q + proj (t • n) (-q + x) = Phi n q h t x := by
    intro x; rw [proj, den, Phi, neg_add_eq_sub]
  have bS : S.body = (fun x => -q + x) '' R.body := R.shift_body q
  have pos : ∀ x ∈ R.body, 0 < 1 + t * (⟪n, x⟫ - h) := by
    intro x hx; rw [← den]; exact hξ _ (by rw [bS]; exact ⟨x, hx, rfl⟩)
  have inn : ∀ x, ⟪n, Phi n q h t x⟫ - h = (1 + t * (⟪n, x⟫ - h))⁻¹ * (⟪n, x⟫ - h) := by
    intro x; rw [Phi, inner_add_right, inner_smul_right, inner_sub_right, qh]; ring
  have cen : ⟪n, T.centroid⟫ = 0 := by
    rw [centroid, hT, projective_body, setAverage_eq,
      integral_image_eq_integral_abs_det_fderiv_smul volume S.compact.measurableSet
        (fun x hx => (proj_deriv (t • n) (hξ x hx)).hasFDerivWithinAt)]
    · have : ∫ x in S.body, |((1 + ⟪t • n, x⟫)⁻¹ • ContinuousLinearMap.id ℝ E +
          ((-((1 + ⟪t • n, x⟫) ^ 2)⁻¹) • innerSL ℝ (t • n)).smulRight x).det| • proj (t • n) x
          = ∫ x in S.body, ((1 + ⟪t • n, x⟫) ^ 5)⁻¹ • x := by
        refine setIntegral_congr_fun S.compact.measurableSet fun x hx => ?_
        have p := hξ x hx
        beta_reduce
        rw [proj_det (t • n) p, abs_of_pos (by positivity), proj, smul_smul]
        congr 1; field_simp
      rw [this, inner_smul_right, h0, mul_zero]
    · intro x hx y hy e
      have px := hξ x hx
      have py := hξ y hy
      have := congrArg (fun z => (1 - ⟪t • n, z⟫)⁻¹ • z) e
      have k : ∀ z : E, 0 < 1 + ⟪t • n, z⟫ → (1 - ⟪t • n, proj (t • n) z⟫)⁻¹ • proj (t • n) z = z := fun z hz => by
        have : 1 - ⟪t • n, proj (t • n) z⟫ = (1 + ⟪t • n, z⟫)⁻¹ := by
          rw [proj, inner_smul_right]; field_simp; ring
        rw [this, proj, inv_inv, smul_smul, mul_inv_cancel₀ hz.ne', one_smul]
      simpa only [k x px, k y py] using this
  refine ⟨q, t, T.shift (-q), qh, pos, fun v => ?_, ?_, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · rw [← ph]
    change proj (t • n) (R.p v - q) - -q = _
    rw [sub_neg_eq_add, add_comm, sub_eq_neg_add]
  · rw [shift_body, hT, projective_body, bS, image_image, image_image]
    refine image_congr fun x _ => ?_
    rw [neg_neg, ph]
  · rw [Phi, hx]; simp
  · have p := inv_pos.2 (pos x hx)
    have e := inn x
    constructor
    · rw [← sub_pos, e, mul_pos_iff_of_pos_left p, sub_pos]
    · rw [← sub_neg, e, ← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left p, neg_pos, sub_neg]
  · rw [shift_centroid, sub_neg_eq_add, inner_add_right, cen, qh, zero_add]
end Realization

/-! ### Lemma 8.5 -/

/-- If ⟪u, x⟫ ≤ H on a convex body that contains 0, its mean is at most 3H/4. Compare the body with
its copies shrunk towards 0. -/
theorem mean_le {K : Set E} (hK : IsCompact K) (hc : Convex ℝ K) (z : (0:E) ∈ K) {u : E} {H : ℝ} (hu : ∀ x ∈ K, ⟪u, x⟫ ≤ H) :
    4 * ∫ x in K, ⟪u, x⟫ ≤ 3 * (H * volume.real K) := by
  set I := ∫ x in K, ⟪u, x⟫ with hI
  set W := H * volume.real K with hW
  have cu : Continuous fun x : E => ⟪u, x⟫ := by fun_prop
  have iu : ∀ t : ℝ, IntegrableOn (fun x : E => H - t * ⟪u, x⟫) K := fun t =>
    (by fun_prop : Continuous fun x : E => H - t * ⟪u, x⟫).continuousOn.integrableOn_compact hK
  have val : ∀ t : ℝ, ∫ x in K, (H - t * ⟪u, x⟫) = W - t * I := by
    intro t
    rw [integral_sub (continuousOn_const.integrableOn_compact hK) ((cu.const_mul t).continuousOn.integrableOn_compact hK),
      setIntegral_const, integral_const_mul, smul_eq_mul, mul_comm]
  have step : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ (1 + t + t^2) * W - (1 + t + t^2 + t^3) * I := by
    rintro t ⟨t0, t1⟩
    have sub : t • K ⊆ K := by
      rintro _ ⟨x, hx, rfl⟩
      have := hc hx z t0.le (sub_nonneg.2 t1.le) (by ring)
      simpa using this
    have a := Measure.setIntegral_comp_smul_of_pos (volume : Measure E) (fun x : E => H - 1 * ⟪u, x⟫) K t0
    have b : ∫ x in t • K, (H - 1 * ⟪u, x⟫) ≤ ∫ x in K, (H - 1 * ⟪u, x⟫) := by
      refine setIntegral_mono_set (iu 1) ?_ (HasSubset.Subset.eventuallyLE sub)
      exact (ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall fun x hx => by
        have := hu x hx; simp only [Pi.zero_apply]; linarith)
    simp only [inner_smul_right, one_mul] at a
    have v1 := val t
    have v2 := val 1
    simp only [one_mul] at b v2
    rw [v1, finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ (by positivity)] at a
    rw [← a, v2] at b
    have : 0 ≤ (1 - t) * ((1 + t + t^2) * W - (1 + t + t^2 + t^3) * I) := by nlinarith
    exact nonneg_of_mul_nonneg_right this (sub_pos.2 t1)
  have cl : IsClosed {t : ℝ | 0 ≤ (1 + t + t^2) * W - (1 + t + t^2 + t^3) * I} := isClosed_le (by fun_prop) (by fun_prop)
  have : (1:ℝ) ∈ closure (Ioo (0:ℝ) 1) := by rw [closure_Ioo (by norm_num)]; norm_num
  have := cl.closure_subset_iff.2 step this
  simp only [mem_setOf_eq] at this; linarith

/-- **Lemma 8.5 (centroid bound).** For a three-dimensional convex body K with centroid g,
the set g - (K - g)/3 is contained in K. -/
theorem centroid_bound {K : Set E} (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty) :
    ∀ x ∈ K, (⨍ y in K, y) - (1/3 : ℝ) • (x - ⨍ y in K, y) ∈ K := by
  intro x hx
  set g := ⨍ y in K, y with hg
  by_contra c
  obtain ⟨φ, h, h1, h2⟩ := geometric_hahn_banach_closed_point hc hK.isClosed c
  set u := (InnerProductSpace.toDual ℝ E).symm φ
  have e : ∀ y, φ y = ⟪u, y⟫ := fun y => InnerProductSpace.toDual_symm_apply.symm
  simp only [e] at h1 h2
  obtain ⟨y₀, hy₀⟩ := hi
  have V0 : 0 < volume.real K := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds _ (mem_interior_iff_mem_nhds.1 hy₀)).ne' hK.measure_lt_top.ne
  -- move x to the origin
  have mp := measurePreserving_add_left (volume : Measure E) (-x)
  have em : MeasurableEmbedding fun y : E => -x + y := (MeasurableEquiv.addLeft (-x)).measurableEmbedding
  have hK' : IsCompact ((fun y => -x + y) '' K) := hK.image (by fun_prop)
  have hc' : Convex ℝ ((fun y => -x + y) '' K) := hc.translate (-x)
  have vol : volume.real ((fun y => -x + y) '' K) = volume.real K := by
    rw [measureReal_def, measureReal_def, ← mp.measure_preimage_emb em, preimage_image_eq _ em.injective]
  have m := mean_le hK' hc' ⟨x, hx, by simp⟩ (u := u) (H := h - ⟪u, x⟫) (by
    rintro _ ⟨y, hy, rfl⟩
    rw [inner_add_right, inner_neg_right]; have := h1 y hy; linarith)
  rw [vol, mp.setIntegral_image_emb em] at m
  have iy : IntegrableOn (fun y : E => y) K := continuousOn_id.integrableOn_compact hK
  have gi : ⟪u, g⟫ * volume.real K = ∫ y in K, ⟪u, y⟫ := by
    rw [integral_inner iy, hg, setAverage_eq, inner_smul_right]; field_simp
  have : ∫ y in K, ⟪u, -x + y⟫ = (⟪u, g⟫ - ⟪u, x⟫) * volume.real K := by
    simp only [inner_add_right, inner_neg_right]
    rw [integral_add (continuousOn_const.integrableOn_compact hK) ((by fun_prop : Continuous fun y : E => ⟪u, y⟫).continuousOn.integrableOn_compact hK),
      setIntegral_const, ← gi, smul_eq_mul]; ring
  rw [this] at m
  have m : 4 * (⟪u, g⟫ - ⟪u, x⟫) ≤ 3 * (h - ⟪u, x⟫) := by
    by_contra c; push Not at c
    have := mul_lt_mul_of_pos_right c V0; linarith
  rw [inner_sub_right, inner_smul_right, inner_sub_right] at h2
  linarith
end Realize
