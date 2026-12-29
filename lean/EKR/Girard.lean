/-
  Wedges and Girard's theorem, from the definition by volume.
-/
import EKR.Vertices
set_option linter.all false
set_option linter.deprecated false

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal Real
namespace Realize

/-- the solid angle of a set of directions, as a fraction of the sphere -/
noncomputable def ang (C : Set E) : ℝ :=
  volume.real (Metric.ball (0:E) 1 ∩ C) / volume.real (Metric.ball (0:E) 1)

theorem ball_pos' : 0 < volume.real (Metric.ball (0:E) 1) :=
  ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne

theorem ang_nonneg (C : Set E) : 0 ≤ ang C := by unfold ang; positivity
theorem ang_univ : ang univ = 1 := by rw [ang, inter_univ, div_self ball_pos'.ne']

theorem ang_congr {C D : Set E} (h : C =ᵐ[volume] D) : ang C = ang D := by
  have : (Metric.ball (0:E) 1 ∩ C : Set E) =ᵐ[volume] (Metric.ball (0:E) 1 ∩ D : Set E) := by
    filter_upwards [h] with x hx
    have hx' : (x ∈ C) = (x ∈ D) := hx
    change (x ∈ Metric.ball (0:E) 1 ∧ x ∈ C) = (x ∈ Metric.ball (0:E) 1 ∧ x ∈ D)
    rw [hx']
  unfold ang; rw [measureReal_congr this]

theorem ang_mono {C D : Set E} (h : C ⊆ D) : ang C ≤ ang D := by
  unfold ang
  gcongr
  exact measure_ne_top_of_subset inter_subset_left measure_ball_lt_top.ne

theorem ang_add {C D : Set E} (hD : MeasurableSet D) (h : Disjoint C D) : ang (C ∪ D) = ang C + ang D := by
  unfold ang
  rw [inter_union_distrib_left, measureReal_union (h.mono inter_subset_right inter_subset_right)
    (measurableSet_ball.inter hD) (measure_ne_top_of_subset inter_subset_left measure_ball_lt_top.ne)
    (measure_ne_top_of_subset inter_subset_left measure_ball_lt_top.ne), add_div]

theorem ang_iso (L : E ≃ₗᵢ[ℝ] E) (C : Set E) : ang (L ⁻¹' C) = ang C := by
  unfold ang
  congr 1
  have : Metric.ball (0:E) 1 ∩ L ⁻¹' C = L ⁻¹' (Metric.ball (0:E) 1 ∩ C) := by
    ext x; simp
  rw [this, measureReal_def, measureReal_def]
  exact congrArg ENNReal.toReal (L.measurePreserving.measure_preimage_equiv (f := L.toMeasurableEquiv) _)

/-- a plane through 0 has measure zero -/
theorem null_perp {n : E} (hn : n ≠ 0) : volume {x : E | ⟪n, x⟫ = 0} = 0 := by
  have : {x : E | ⟪n, x⟫ = 0} = (LinearMap.ker (innerₛₗ ℝ n) : Set E) := by ext; simp
  rw [this]
  refine Measure.addHaar_submodule _ _ fun h => hn ?_
  have : n ∈ LinearMap.ker (innerₛₗ ℝ n) := by rw [h]; trivial
  simpa using this

/-- directions on the positive side of the plane with normal n -/
def half (n : E) : Set E := {x | 0 < ⟪n, x⟫}
theorem half_open (n : E) : IsOpen (half n) := isOpen_lt continuous_const (by fun_prop)

theorem ang_split {n : E} (hn : n ≠ 0) {C : Set E} (hC : MeasurableSet C) :
    ang C = ang (C ∩ half n) + ang (C ∩ half (-n)) := by
  rw [← ang_add]
  · refine ang_congr ?_
    have h0 := null_perp hn
    rw [← compl_compl {x : E | ⟪n, x⟫ = 0}] at h0
    have : ∀ᵐ x : E, ⟪n, x⟫ ≠ 0 := h0
    filter_upwards [this] with x hx
    apply propext
    change x ∈ C ↔ x ∈ C ∩ half n ∪ C ∩ half (-n)
    simp only [mem_union, mem_inter_iff, half, mem_setOf_eq, inner_neg_left]
    rcases lt_or_gt_of_ne hx with h | h
    · constructor
      · intro c; right; exact ⟨c, by linarith⟩
      · rintro (⟨c, -⟩ | ⟨c, -⟩) <;> exact c
    · constructor
      · intro c; left; exact ⟨c, h⟩
      · rintro (⟨c, -⟩ | ⟨c, -⟩) <;> exact c
  · exact hC.inter (half_open _).measurableSet
  · rw [Set.disjoint_left]
    rintro x ⟨-, h1⟩ ⟨-, h2⟩
    simp only [half, mem_setOf_eq, inner_neg_left] at h1 h2; linarith


/-! ### A wedge between two planes, by polar coordinates -/

/-- (z, (x, y)) as a point of space -/
noncomputable def glue (p : ℝ × ℝ × ℝ) : E := !₂[p.1, p.2.1, p.2.2]

theorem glue_mp : MeasurePreserving glue := by
  have h1 : MeasurePreserving (Prod.map (id : ℝ → ℝ) (MeasurableEquiv.finTwoArrow (α := ℝ)).symm) :=
    (MeasurePreserving.id _).prod (volume_preserving_finTwoArrow ℝ).symm
  have h2 := ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm).comp h1
  have h3 := (PiLp.volume_preserving_toLp (Fin 3)).comp h2
  convert h3 using 1
  ext p i
  fin_cases i <;> rfl

/-- the radial part, the same for all sectors -/
noncomputable def rad : ℝ≥0∞ :=
  ∫⁻ z : ℝ, ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r * (if z ^ 2 + r ^ 2 < 1 then 1 else 0)

theorem vol_sector {C : Set E} (hC : MeasurableSet C) {I : Set ℝ} (hI : MeasurableSet I)
    (h : ∀ z r α : ℝ, 0 < r → α ∈ Ioo (-π) π → (glue (z, r * Real.cos α, r * Real.sin α) ∈ C ↔ α ∈ I)) :
    volume (Metric.ball (0:E) 1 ∩ C) = rad * volume (I ∩ Ioo (-π) π) := by
  classical
  have mS : MeasurableSet (Metric.ball (0:E) 1 ∩ C) := measurableSet_ball.inter hC
  rw [← glue_mp.measure_preimage mS.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply (glue_mp.measurable mS), rad, ← lintegral_mul_const']
  · refine lintegral_congr fun z => ?_
    have m2 : MeasurableSet (Prod.mk z ⁻¹' (glue ⁻¹' (Metric.ball (0:E) 1 ∩ C))) :=
      measurable_prodMk_left (glue_mp.measurable mS)
    rw [← lintegral_indicator_one m2, ← lintegral_comp_polarCoord_symm, polarCoord_target,
      Measure.volume_eq_prod, ← Measure.prod_restrict]
    have e : ∀ᵐ p ∂((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioo (-π) π))),
        ENNReal.ofReal p.1 • (Prod.mk z ⁻¹' (glue ⁻¹' (Metric.ball (0:E) 1 ∩ C))).indicator (1 : ℝ × ℝ → ℝ≥0∞) (polarCoord.symm p)
        = (ENNReal.ofReal p.1 * (if z ^ 2 + p.1 ^ 2 < 1 then 1 else 0)) * I.indicator 1 p.2 := by
      rw [Measure.prod_restrict]
      refine (ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioo)).2 (Eventually.of_forall ?_)
      rintro ⟨r, α⟩ ⟨hr, hα⟩
      have hr : 0 < r := hr
      have k := h z r α hr hα
      have b : glue (z, r * Real.cos α, r * Real.sin α) ∈ Metric.ball (0:E) 1 ↔ z ^ 2 + r ^ 2 < 1 := by
        rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [glue, Real.norm_eq_abs, sq_abs]
        have : z ^ 2 + (r * Real.cos α) ^ 2 + (r * Real.sin α) ^ 2 = z ^ 2 + r ^ 2 := by
          have := Real.sin_sq_add_cos_sq α; linear_combination r ^ 2 * this
        constructor <;> intro h <;> [rw [← this]; rw [← this] at h] <;> exact h
      simp only [polarCoord_symm_apply, Set.indicator, mem_preimage, mem_inter_iff, b, k, Pi.one_apply, smul_eq_mul]
      by_cases c1 : z ^ 2 + r ^ 2 < 1 <;> by_cases c2 : α ∈ I <;> simp [c1, c2]
    rw [lintegral_congr_ae e, lintegral_prod_mul (f := fun r : ℝ => ENNReal.ofReal r * (if z ^ 2 + r ^ 2 < 1 then 1 else 0)) (g := fun a : ℝ => I.indicator (1 : ℝ → ℝ≥0∞) a)]
    · congr 1
      rw [lintegral_indicator_one hI, Measure.restrict_apply hI]
    · refine Measurable.aemeasurable ?_
      refine (ENNReal.measurable_ofReal).mul (Measurable.ite ?_ measurable_const measurable_const)
      exact measurableSet_lt (by fun_prop) measurable_const
    · exact ((measurable_one).indicator hI).aemeasurable
  · exact measure_ne_top_of_subset inter_subset_right (by simp)

theorem ang_sector {C : Set E} (hC : MeasurableSet C) {I : Set ℝ} (hI : MeasurableSet I)
    (h : ∀ z r α : ℝ, 0 < r → α ∈ Ioo (-π) π → (glue (z, r * Real.cos α, r * Real.sin α) ∈ C ↔ α ∈ I)) :
    ang C = volume.real (I ∩ Ioo (-π) π) / (2 * π) := by
  have a := vol_sector hC hI h
  have b := vol_sector (C := univ) MeasurableSet.univ (I := univ) MeasurableSet.univ (by simp)
  rw [inter_univ, univ_inter, Real.volume_Ioo] at b
  have b' : volume.real (Metric.ball (0:E) 1) = rad.toReal * (2 * π) := by
    rw [measureReal_def, b, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]; ring
  have p := ball_pos'
  rw [b'] at p
  have : rad.toReal ≠ 0 := by rintro h; rw [h, zero_mul] at p; exact lt_irrefl _ p
  rw [ang, b', measureReal_def, a, ENNReal.toReal_mul, measureReal_def]
  field_simp

/-- a coordinate system in which u points along the second axis and v lies in the plane of the
second and third axes, on the side of the third -/
theorem frame {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : ∃ L : E ≃ₗᵢ[ℝ] E,
    (∀ x, ⟪u, x⟫ = L x 1) ∧
    ∀ x, ⟪v, x⟫ = Real.cos (InnerProductGeometry.angle u v) * L x 1 + Real.sin (InnerProductGeometry.angle u v) * L x 2 := by
  set φ := InnerProductGeometry.angle u v with hφ
  have hc : Real.cos φ = ⟪u, v⟫ := by rw [hφ, InnerProductGeometry.cos_angle, hu, hv]; simp
  have hs0 : 0 ≤ Real.sin φ := InnerProductGeometry.sin_angle_nonneg u v
  have uu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have vv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  obtain ⟨w, hw, wu, hvw⟩ : ∃ w : E, ‖w‖ = 1 ∧ ⟪w, u⟫ = 0 ∧ v = Real.cos φ • u + Real.sin φ • w := by
    have nd : ‖v - Real.cos φ • u‖ ^ 2 = Real.sin φ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left,
        inner_smul_right, inner_smul_left, inner_smul_right, uu, vv, real_inner_comm u v, ← hc]
      have := Real.sin_sq_add_cos_sq φ
      simp only [conj_trivial]; linear_combination -this
    have nd' : ‖v - Real.cos φ • u‖ = Real.sin φ := by
      rw [← abs_of_nonneg (norm_nonneg _), ← abs_of_nonneg hs0]; exact (sq_eq_sq_iff_abs_eq_abs _ _).1 nd
    rcases hs0.eq_or_lt with s0 | s0
    · obtain ⟨w, hw, w1, -⟩ := perp u 0
      refine ⟨w, hw, w1, ?_⟩
      rw [← s0, zero_smul, add_zero]
      rw [← s0, norm_eq_zero, sub_eq_zero] at nd'; exact nd'
    · refine ⟨(Real.sin φ)⁻¹ • (v - Real.cos φ • u), ?_, ?_, ?_⟩
      · rw [norm_smul, nd', norm_inv, Real.norm_of_nonneg s0.le, inv_mul_cancel₀ s0.ne']
      · rw [inner_smul_left, inner_sub_left, inner_smul_left, uu, real_inner_comm, ← hc]; simp
      · rw [smul_smul, mul_inv_cancel₀ s0.ne', one_smul]; abel
  obtain ⟨t, ht, tu, tw⟩ := perp u w
  have on : Orthonormal ℝ ![t, u, w] := by
    constructor
    · intro i; fin_cases i <;> simp [ht, hu, hw]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [tu, tw, wu, real_inner_comm t, real_inner_comm w] at hij ⊢
  have sp : ⊤ ≤ Submodule.span ℝ (range ![t, u, w]) := by
    rw [on.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)]
  set b := OrthonormalBasis.mk on sp with hb
  have b1 : b 1 = u := by simp [hb]
  have b2 : b 2 = w := by simp [hb]
  refine ⟨b.repr, fun x => ?_, fun x => ?_⟩
  · rw [b.repr_apply_apply, b1]
  · rw [b.repr_apply_apply, b.repr_apply_apply, b1, b2]
    nth_rw 1 [hvw]
    rw [inner_add_left, inner_smul_left, inner_smul_left]; simp

theorem cos_pos_iff {β : ℝ} (h1 : -(3 * π / 2) ≤ β) (h2 : β ≤ π / 2) :
    0 < Real.cos β ↔ β ∈ Ioo (-(π / 2)) (π / 2) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra c; push Not at c
      have : Real.cos (β + π) = - Real.cos β := Real.cos_add_pi β
      have := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (x := β + π) (by linarith) (by linarith)
      linarith
    · refine lt_of_le_of_ne h2 ?_
      rintro rfl; rw [Real.cos_pi_div_two] at h; exact lt_irrefl _ h
  · exact fun h => Real.cos_pos_of_mem_Ioo h

/-- **The wedge between two planes** takes up its dihedral angle divided by 2π. -/
theorem wedge {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    ang (half u ∩ half v) = (π - InnerProductGeometry.angle u v) / (2 * π) := by
  have scale : ∀ {n : E}, n ≠ 0 → half n = half (‖n‖⁻¹ • n) := by
    intro n hn
    ext x
    have : 0 < ‖n‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hn)
    simp only [half, mem_setOf_eq, inner_smul_left, conj_trivial]
    exact (mul_pos_iff_of_pos_left this).symm
  have un : ∀ {n : E}, n ≠ 0 → ‖‖n‖⁻¹ • n‖ = 1 := fun hn => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hn)]
  have ea : InnerProductGeometry.angle (‖u‖⁻¹ • u) (‖v‖⁻¹ • v) = InnerProductGeometry.angle u v := by
    rw [InnerProductGeometry.angle_smul_left_of_pos _ _ (inv_pos.2 (norm_pos_iff.2 hu)),
      InnerProductGeometry.angle_smul_right_of_pos _ _ (inv_pos.2 (norm_pos_iff.2 hv))]
  rw [scale hu, scale hv, ← ea]
  obtain ⟨L, h1, h2⟩ := frame (un hu) (un hv)
  set φ := InnerProductGeometry.angle (‖u‖⁻¹ • u) (‖v‖⁻¹ • v)
  have p0 : 0 ≤ φ := InnerProductGeometry.angle_nonneg _ _
  have p1 : φ ≤ π := InnerProductGeometry.angle_le_pi _ _
  have pp := Real.pi_pos
  set C : Set E := {y | 0 < y 1 ∧ 0 < Real.cos φ * y 1 + Real.sin φ * y 2} with hC
  have e : half (‖u‖⁻¹ • u) ∩ half (‖v‖⁻¹ • v) = L ⁻¹' C := by
    ext x; simp only [half, mem_inter_iff, mem_setOf_eq, h1, h2, hC, mem_preimage]
  rw [e, ang_iso, ang_sector (I := Ioo (φ - π / 2) (π / 2))]
  · have : Ioo (φ - π / 2) (π / 2) ∩ Ioo (-π) π = Ioo (φ - π / 2) (π / 2) :=
      inter_eq_left.2 (Ioo_subset_Ioo (by linarith) (by linarith))
    rw [this, Real.volume_real_Ioo_of_le (by linarith)]; ring
  · exact ((isOpen_lt (f := fun _ : E => (0:ℝ)) (g := fun y : E => y 1) continuous_const (by fun_prop)).inter
      (isOpen_lt (f := fun _ : E => (0:ℝ)) (g := fun y : E => Real.cos φ * y 1 + Real.sin φ * y 2)
        continuous_const (by fun_prop))).measurableSet
  · exact measurableSet_Ioo
  · intro z r α hr hα
    have f1 : glue (z, r * Real.cos α, r * Real.sin α) 1 = r * Real.cos α := rfl
    have f2 : glue (z, r * Real.cos α, r * Real.sin α) 2 = r * Real.sin α := rfl
    simp only [hC, mem_setOf_eq, f1, f2]
    have g : Real.cos φ * (r * Real.cos α) + Real.sin φ * (r * Real.sin α) = r * Real.cos (α - φ) := by
      rw [Real.cos_sub]; ring
    rw [g, mul_pos_iff_of_pos_left hr, mul_pos_iff_of_pos_left hr]
    have c1 : 0 < Real.cos α ↔ α ∈ Ioo (-(π / 2)) (π / 2) := by
      rcases le_total α 0 with h | h
      · exact cos_pos_iff (by linarith [hα.1]) (by linarith)
      · rw [← Real.cos_neg, cos_pos_iff (by linarith [hα.2]) (by linarith)]
        constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
    rw [c1]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩
      have := (cos_pos_iff (by linarith) (by linarith)).1 c
      exact ⟨by linarith [this.1], b⟩
    · rintro ⟨a, b⟩
      exact ⟨⟨by linarith, b⟩, (cos_pos_iff (by linarith) (by linarith)).2 ⟨by linarith, by linarith⟩⟩

/-- **Girard's theorem**: a triangle on the sphere, given by three half-spaces. -/
theorem girard {a b c : E} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ang (half a ∩ half b ∩ half c) = ((π - InnerProductGeometry.angle a b) +
      (π - InnerProductGeometry.angle b c) + (π - InnerProductGeometry.angle a c) - π) / (4 * π) := by
  have pp := Real.pi_pos
  have m := fun n : E => (half_open n).measurableSet
  have ng : ∀ x y z : E, ang (half x ∩ half y ∩ half z) = ang (half (-x) ∩ half (-y) ∩ half (-z)) := by
    intro x y z
    rw [← ang_iso (LinearIsometryEquiv.neg ℝ) (half (-x) ∩ half (-y) ∩ half (-z))]
    congr 1; ext p; simp [half]
  have na : -a ≠ 0 := neg_ne_zero.2 ha
  have t := ang_univ
  rw [ang_split ha MeasurableSet.univ, univ_inter, univ_inter, ang_split hb (m a), ang_split hb (m (-a)),
    ang_split hc ((m a).inter (m b)), ang_split hc ((m a).inter (m (-b))),
    ang_split hc ((m (-a)).inter (m b)), ang_split hc ((m (-a)).inter (m (-b)))] at t
  have w1 := wedge ha hb
  have w2 := wedge hb hc
  have w3 := wedge ha hc
  rw [ang_split hc ((m a).inter (m b))] at w1
  rw [ang_split ha ((m b).inter (m c))] at w2
  rw [ang_split hb ((m a).inter (m c))] at w3
  have r1 : half b ∩ half c ∩ half a = half a ∩ half b ∩ half c := by ext; simp only [mem_inter_iff]; tauto
  have r2 : half b ∩ half c ∩ half (-a) = half (-a) ∩ half b ∩ half c := by ext; simp only [mem_inter_iff]; tauto
  have r3 : half a ∩ half c ∩ half b = half a ∩ half b ∩ half c := by ext; simp only [mem_inter_iff]; tauto
  have r4 : half a ∩ half c ∩ half (-b) = half a ∩ half (-b) ∩ half c := by ext; simp only [mem_inter_iff]; tauto
  rw [r1, r2] at w2
  rw [r3, r4] at w3
  have n1 := ng a b c
  have n2 := ng a b (-c)
  have n3 := ng a (-b) c
  have n4 := ng (-a) b c
  simp only [neg_neg] at n1 n2 n3 n4
  have : ang (half a ∩ half b ∩ half c) = ((π - InnerProductGeometry.angle a b) / (2 * π) +
      (π - InnerProductGeometry.angle b c) / (2 * π) + (π - InnerProductGeometry.angle a c) / (2 * π) - 1 / 2) / 2 := by
    linarith
  rw [this]; field_simp; ring
end Realize
