/-
  Lemma 7.2, and Theorem 7.3 for the true weights.
-/
import EKR.Octahedron
set_option linter.all false
set_option linter.deprecated false

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Real
namespace Realize.Octa
open Solids (octa pos)
variable {a : Fin 3 → ℝ}

/-- the affine map that swaps the i-th coordinate with 1 - y₀ - y₁ - y₂ -/
noncomputable def swapL (i : Fin 3) : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap (LinearMap.transvection
    (-((innerₛₗ ℝ (!₂[1, 1, 1] : E)) + innerₛₗ ℝ (EuclideanSpace.single i (1:ℝ) : E))) (EuclideanSpace.single i (1:ℝ)))
noncomputable def swap (i : Fin 3) (y : E) : E := swapL i y + EuclideanSpace.single i (1:ℝ)

theorem swap_apply (i j : Fin 3) (y : E) : swap i y j = if j = i then 1 - (y 0 + y 1 + y 2) else y j := by
  simp only [swap, swapL, LinearMap.coe_toContinuousLinearMap', LinearMap.transvection.apply]
  simp only [PiLp.add_apply, PiLp.smul_apply, LinearMap.neg_apply, LinearMap.add_apply, innerₛₗ_apply_apply, inn,
    EuclideanSpace.inner_single_left, PiLp.single_apply, smul_eq_mul]
  split_ifs with h
  · subst h; simp; ring
  · simp

theorem swap_det (i : Fin 3) : (swapL i).det = -1 := by
  rw [ContinuousLinearMap.det]
  simp only [swapL, LinearMap.coe_toContinuousLinearMap]
  rw [LinearMap.transvection.det]
  simp only [LinearMap.neg_apply, LinearMap.add_apply, innerₛₗ_apply_apply, inn, EuclideanSpace.inner_single_left]
  fin_cases i <;> simp <;> norm_num

theorem swap_swap (i : Fin 3) (y : E) : swap i (swap i y) = y := by
  ext j
  rw [swap_apply]
  split_ifs with h
  · subst h; simp only [swap_apply]; fin_cases j <;> simp <;> ring
  · rw [swap_apply, if_neg h]

theorem swap_mem (i : Fin 3) {y : E} (hy : y ∈ simplex) : swap i y ∈ simplex := by
  obtain ⟨h, h1⟩ := hy
  have h0 := h 0; have h1' := h 1; have h2 := h 2
  constructor
  · intro j; rw [swap_apply]; split_ifs
    · linarith
    · exact h j
  · simp only [swap_apply]; fin_cases i <;> simp <;> linarith

theorem int_simplex (g : E → ℝ) (hg : Continuous g) : IntegrableOn g simplex volume :=
  hg.continuousOn.integrableOn_compact simplex_compact

theorem simplex_mean (i : Fin 3) : 4 * ∫ y in simplex, y i = volume.real simplex := by
  have key : ∀ i : Fin 3, ∫ y in simplex, y i = volume.real simplex - ((∫ y in simplex, y 0) + (∫ y in simplex, y 1) + ∫ y in simplex, y 2) := by
    intro i
    have im : swap i '' simplex = simplex := by
      apply Subset.antisymm
      · rintro _ ⟨y, hy, rfl⟩; exact swap_mem i hy
      · exact fun y hy => ⟨swap i y, swap_mem i hy, swap_swap i y⟩
    have e := integral_image_eq_integral_abs_det_fderiv_smul volume simplex_closed.measurableSet
      (f := swap i) (f' := fun _ => swapL i) (fun y _ => ((swapL i).hasFDerivAt.add_const _).hasFDerivWithinAt)
      (fun x _ y _ h => by rw [← swap_swap i x, h, swap_swap]) (fun y : E => y i)
    rw [im] at e
    rw [e]
    simp only [swap_det, swap_apply, if_true, abs_neg, abs_one, one_smul]
    have c : ∀ j : Fin 3, Continuous fun y : E => y j := fun j => by fun_prop
    rw [integral_sub (int_simplex (fun _ => (1:ℝ)) continuous_const) (int_simplex (fun y => y 0 + y 1 + y 2) (by fun_prop)),
      integral_add (int_simplex (fun y => y 0 + y 1) (by fun_prop)) (int_simplex _ (c 2)),
      integral_add (int_simplex _ (c 0)) (int_simplex _ (c 1))]
    simp
  have h0 := key 0; have h1 := key 1; have h2 := key 2
  have hi := key i
  linarith

theorem simplex_pos : 0 < volume.real simplex := by
  refine ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds (x := (!₂[1/4, 1/4, 1/4] : E)) _ ?_).ne'
    simplex_compact.measure_lt_top.ne
  have o : IsOpen ((⋂ i, {y : E | 0 < y i}) ∩ {y | y 0 + y 1 + y 2 < 1}) :=
    (isOpen_iInter_of_finite fun i => isOpen_lt (f := fun _ : E => (0:ℝ)) (g := fun y : E => y i) continuous_const (by fun_prop)).inter
      (isOpen_lt (f := fun y : E => y 0 + y 1 + y 2) (g := fun _ : E => (1:ℝ)) (by fun_prop) continuous_const)
  refine mem_of_superset (o.mem_nhds ?_) ?_
  · refine ⟨mem_iInter.2 fun i => ?_, ?_⟩
    · fin_cases i <;> norm_num
    · norm_num
  · rintro y ⟨h1, h2⟩
    exact ⟨fun i => (mem_iInter.1 h1 i).le, le_of_lt h2⟩

/-- signed axis lengths of an octant -/
noncomputable def qq (a : Fin 3 → ℝ) (f : Fin 3 → Bool) (i : Fin 3) : ℝ := pos a (f i) i

theorem body_eq (ha : ∀ i, 0 < a i) : (P ha).body = ⋃ f, diag (qq a f) '' simplex := by
  ext x
  rw [Realization.mem_body, mem_iUnion]
  change (∀ f, ⟪normal a f, x⟫ ≤ 1) ↔ _
  constructor
  · intro h
    obtain ⟨f, hf⟩ := signs ha x
    refine ⟨f, !₂[(pos a (f 0) 0)⁻¹ * x 0, (pos a (f 1) 1)⁻¹ * x 1, (pos a (f 2) 2)⁻¹ * x 2], ⟨?_, ?_⟩, ?_⟩
    · intro i; have := hf i; fin_cases i <;> exact this
    · have := h f; rw [normal_inn] at this; exact this
    · ext i
      rw [diag_apply]
      have := pos_ne ha (f i) i
      fin_cases i <;> simp only [qq] <;> exact mul_inv_cancel_left₀ this _
  · rintro ⟨f, y, ⟨h, h1⟩, rfl⟩ g
    rw [normal_inn]
    simp only [diag_apply, qq, ← mul_assoc]
    have le : ∀ i, (pos a (g i) i)⁻¹ * pos a (f i) i * y i ≤ y i := fun i => by
      have : (pos a (g i) i)⁻¹ * pos a (f i) i ≤ 1 := by
        by_cases h : g i = f i
        · exact ((ratio ha _ _ _).1 h).le
        · exact ((ratio ha _ _ _).2 h).le.trans zero_le_one
      exact mul_le_of_le_one_left (h i) this
    linarith [le 0, le 1, le 2]

theorem piece (ha : ∀ i, 0 < a i) (f : Fin 3 → Bool) (g : E → ℝ) :
    ∫ x in diag (qq a f) '' simplex, g x = (∏ j, |qq a f j|) * ∫ y in simplex, g (diag (qq a f) y) := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume simplex_closed.measurableSet
      (f' := fun _ => diag (qq a f)) (fun y _ => (diag (qq a f)).hasFDerivAt.hasFDerivWithinAt)]
  · simp only [diag_det, smul_eq_mul, integral_const_mul, Fin.prod_univ_three, abs_mul]
  · intro x _ y _ h
    ext i
    have := congrArg (fun z : E => z i) h
    simp only [diag_apply] at this
    exact mul_left_cancel₀ (pos_ne ha (f i) i) this

theorem total (ha : ∀ i, 0 < a i) (g : E → ℝ) (hg : Continuous g) :
    ∫ x in (P ha).body, g x = ∑ f, (∏ j, |qq a f j|) * ∫ y in simplex, g (diag (qq a f) y) := by
  have comp : ∀ f, IsCompact (diag (qq a f) '' simplex) := fun f => simplex_compact.image (diag _).continuous
  rw [body_eq ha, integral_iUnion_ae (fun f => (comp f).measurableSet.nullMeasurableSet), tsum_fintype]
  · exact Finset.sum_congr rfl fun f _ => piece ha f g
  · intro f g' ne
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
    refine measure_mono_null (t := {x : E | ⟪(EuclideanSpace.single i (1:ℝ) : E), x⟫ = 0}) ?_
      (null_perp (by simp))
    rintro x ⟨⟨y, ⟨hy, -⟩, rfl⟩, ⟨z, ⟨hz, -⟩, e⟩⟩
    have e' := congrArg (fun w : E => w i) e
    simp only [diag_apply, qq] at e'
    simp only [mem_setOf_eq, EuclideanSpace.inner_single_left, conj_trivial, one_mul, diag_apply, qq]
    have h1 := hy i; have h2 := hz i; have h3 := ha i
    cases p : f i <;> cases q : g' i
    · exact absurd (p.trans q.symm) hi
    · rw [p, q] at e'
      simp only [Solids.pos, ite_true, Bool.false_eq_true, ite_false] at e' ⊢
      have := mul_nonneg h3.le h2; linarith
    · rw [p, q] at e'
      simp only [Solids.pos, ite_true, Bool.false_eq_true, ite_false] at e' ⊢
      have := mul_nonneg h3.le h1; linarith
    · exact absurd (p.trans q.symm) hi
  · exact hg.continuousOn.integrableOn_compact (isCompact_iUnion comp)

/-- **Lemma 7.2**: the volume centroid of P(a₁,a₂,a₃) is ((a_i - 1)/4)_i. -/
theorem centroid_eq (ha : ∀ i, 0 < a i) (i : Fin 3) : (P ha).centroid i = (a i - 1) / 4 := by
  classical
  have V0 := simplex_pos
  have vol : volume.real (P ha).body = (∏ j, (a j + 1)) * volume.real simplex := by
    have h := total ha (fun _ => (1:ℝ)) continuous_const
    simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, univ_inter, smul_eq_mul, mul_one] at h
    rw [h]
    have : ∀ f : Fin 3 → Bool, (∏ j, |qq a f j|) * volume.real simplex = (∏ j, |pos a (f j) j|) * volume.real simplex := by
      intro f; rfl
    simp only [this, ← Finset.sum_mul]
    congr 1
    have := (Finset.prod_univ_sum (fun _ : Fin 3 => (Finset.univ : Finset Bool)) (fun j b => |pos a b j|)).symm
    rw [Fintype.piFinset_univ] at this
    rw [this]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [pos, abs_of_pos (ha j)]
  have mom : ∫ x in (P ha).body, x i = (∏ j, (if j = i then a j ^ 2 - 1 else a j + 1)) * ∫ y in simplex, y i := by
    rw [total ha (fun x => x i) (by fun_prop)]
    have : ∀ f : Fin 3 → Bool, (∏ j, |qq a f j|) * ∫ y in simplex, (diag (qq a f) y) i =
        (∏ j, |pos a (f j) j| * (if j = i then pos a (f j) j else 1)) * ∫ y in simplex, y i := by
      intro f
      simp only [diag_apply, integral_const_mul, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true, qq]
      ring
    simp only [this, ← Finset.sum_mul]
    congr 1
    have := (Finset.prod_univ_sum (fun _ : Fin 3 => (Finset.univ : Finset Bool))
      (fun j b => |pos a b j| * (if j = i then pos a b j else 1))).symm
    rw [Fintype.piFinset_univ] at this
    rw [this]
    refine Finset.prod_congr rfl fun j _ => ?_
    rcases eq_or_ne j i with rfl | h
    · simp [pos, abs_of_pos (ha j)]; ring
    · simp [pos, abs_of_pos (ha j), h]
  have e : (P ha).centroid i = (volume.real (P ha).body)⁻¹ * ∫ x in (P ha).body, x i := by
    have int : IntegrableOn (fun x : E => x) (P ha).body volume := continuousOn_id.integrableOn_compact (P ha).compact
    have h := integral_inner (𝕜 := ℝ) int (EuclideanSpace.single i (1:ℝ))
    simp only [EuclideanSpace.inner_single_left, conj_trivial, one_mul] at h
    rw [Realization.centroid, setAverage_eq, PiLp.smul_apply, h]; rfl
  rw [e, vol, mom, ← simplex_mean i]
  have J : 0 < ∫ y in simplex, y i := by have := simplex_mean i; linarith
  have pr : (∏ j, (if j = i then a j ^ 2 - 1 else a j + 1)) = (a i - 1) * ∏ j, (a j + 1) := by
    rw [Fin.prod_univ_three, Fin.prod_univ_three]; fin_cases i <;> simp <;> ring
  have p0 : 0 < ∏ j, (a j + 1) := Finset.prod_pos fun j _ => by linarith [ha j]
  rw [pr]
  generalize (∏ j, (a j + 1)) = p at *
  generalize (∫ y in simplex, y i) = J' at *
  field_simp

/-- The weights in `Solids.lean`, defined there by formulas, are the true solid-angle weights. -/
theorem weight_eq (ha : ∀ i, 0 < a i) (f : Fin 3 → Bool) : (P ha).weight f = Solids.weight a f := by
  set c := (P ha).centroid with hc
  have ci : ∀ i, c i = Solids.centroid a i := centroid_eq ha
  have inside := (P ha).centroid_inside f
  have v : ∀ i j, (corner a (i, f i) - c) j = Solids.vec a f i j := by
    intro i j
    rw [PiLp.sub_apply, ci, Solids.vec, corner, PiLp.single_apply]
  set r := corner a (0, f 0) - c with hr
  set s := corner a (1, f 1) - c with hs
  set t := corner a (2, f 2) - c with ht
  have dt : det r s t = Matrix.det (Matrix.of (Solids.vec a f)) := by
    rw [det, cr_inn, Matrix.det_fin_three]
    simp only [hr, hs, ht, v, Matrix.of_apply]; ring
  have dot : ∀ (x y : E) (x' y' : Fin 3 → ℝ), (∀ j, x j = x' j) → (∀ j, y j = y' j) → ⟪x, y⟫ = Solids.dot x' y' := by
    intro x y x' y' h1 h2; rw [inn, Solids.dot]; simp only [h1, h2]
  have len : ∀ (x : E) (x' : Fin 3 → ℝ), (∀ j, x j = x' j) → ‖x‖ = Solids.len x' := by
    intro x x' h; rw [Solids.len, ← dot x x x' x' h h, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have d0 : det r s t ≠ 0 := by
    have e : det r s t = pos a (f 0) 0 * pos a (f 1) 1 * pos a (f 2) 2 * (1 - ⟪normal a f, c⟫) := by
      have h0 := pos_ne ha (f 0) 0; have h1 := pos_ne ha (f 1) 1; have h2 := pos_ne ha (f 2) 2
      rw [det, cr_inn, normal_inn]
      simp only [hr, hs, ht, corner, PiLp.sub_apply, PiLp.single_apply]
      simp
      field_simp; ring
    rw [e]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pos_ne ha _ _) (pos_ne ha _ _)) (pos_ne ha _ _)) ?_
    have : ⟪normal a f, c⟫ < 1 := inside
    linarith
  rw [Realization.weight, Realization.solid_eq, (P ha).cone_tri inside (face_iff ha f), solid_angle d0, Solids.weight]
  congr 4
  · rw [den, Solids.D, len r _ (v 0), len s _ (v 1), len t _ (v 2), dot r s _ _ (v 0) (v 1),
      dot s t _ _ (v 1) (v 2), dot t r _ _ (v 2) (v 0)]
  · rw [dt, Solids.N]

theorem opt_eq (w : (Fin 3 → Bool) → ℝ) (A) : Realize.Optimal octa w A ↔ Solids.Optimal octa w A := Iff.rfl

/-- **Theorem 7.3** for the true weights of the solids P(t,1,1) and P(t,t,t), t > 1. -/
theorem switch (t : ℝ) (ht : 1 < t) (h1 : ∀ i, 0 < (![t, 1, 1] : Fin 3 → ℝ) i) (h2 : ∀ i, 0 < (![t, t, t] : Fin 3 → ℝ) i)
    (A : Finset (Fin 3 → Bool)) :
    (Realize.Optimal octa (P h1).weight A ↔ A = Realize.star octa (0, true)) ∧
    (Realize.Optimal octa (P h2).weight A ↔ A = Solids.H) := by
  rw [funext (weight_eq h1), funext (weight_eq h2)]
  exact ⟨Solids.switch_star ht A, Solids.switch_nonstar ht A⟩
end Realize.Octa
