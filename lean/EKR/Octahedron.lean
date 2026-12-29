/-
  The octahedra P(a1,a2,a3) as solids, Lemma 7.1.
-/
import EKR.SolidAngle
import EKR.Solids
set_option linter.all false
set_option linter.deprecated false

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Real
namespace Realize
variable {F V : Type} {inc : F → V → Prop}

/-- a triangular face is seen in the directions between its three corners -/
theorem Realization.cone_tri (R : Realization inc) {q : E} {f : F} (hq : ⟪R.a f, q⟫ < R.b f) {r s t : E}
    (hf : ∀ x, x ∈ R.face f ↔ ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧ x = α • r + β • s + γ • t) :
    R.cone q f = cone3 (r - q) (s - q) (t - q) := by
  ext u
  constructor
  · rintro ⟨k, k0, h⟩
    refine ⟨?_, ?_⟩
    · rintro rfl
      rw [smul_zero, add_zero] at h
      exact absurd h.2 hq.ne
    · obtain ⟨α, β, γ, a, b, c, e, h⟩ := (hf _).1 h
      refine ⟨k⁻¹ * α, k⁻¹ * β, k⁻¹ * γ, by positivity, by positivity, by positivity, ?_⟩
      have : k • u = α • (r - q) + β • (s - q) + γ • (t - q) := by
        have : k • u = α • r + β • s + γ • t - (α + β + γ) • q := by rw [← h, e]; module
        rw [this]; module
      rw [← inv_smul_smul₀ k0.ne' u, this]; module
  · rintro ⟨u0, α, β, γ, a, b, c, rfl⟩
    have p : 0 < α + β + γ := by
      refine lt_of_le_of_ne (by positivity) fun h => u0 ?_
      have : α = 0 ∧ β = 0 ∧ γ = 0 := ⟨by linarith, by linarith, by linarith⟩
      rw [this.1, this.2.1, this.2.2]; simp
    refine ⟨(α + β + γ)⁻¹, by positivity, (hf _).2 ⟨(α + β + γ)⁻¹ * α, (α + β + γ)⁻¹ * β, (α + β + γ)⁻¹ * γ,
      by positivity, by positivity, by positivity, by field_simp, ?_⟩⟩
    have : q = ((α + β + γ)⁻¹ * (α + β + γ)) • q := by rw [inv_mul_cancel₀ p.ne', one_smul]
    nth_rw 1 [this]
    module

namespace Octa
open Solids (octa pos)
variable {a : Fin 3 → ℝ}

theorem pos_ne (ha : ∀ i, 0 < a i) (b : Bool) (i : Fin 3) : pos a b i ≠ 0 := by
  unfold pos; split_ifs
  · exact (ha i).ne'
  · norm_num

/-- the corners a_i e_i and -e_i -/
noncomputable def corner (a : Fin 3 → ℝ) (v : Fin 3 × Bool) : E := EuclideanSpace.single v.1 (pos a v.2 v.1)
noncomputable def normal (a : Fin 3 → ℝ) (f : Fin 3 → Bool) : E := !₂[(pos a (f 0) 0)⁻¹, (pos a (f 1) 1)⁻¹, (pos a (f 2) 2)⁻¹]

theorem normal_inn (f : Fin 3 → Bool) (x : E) : ⟪normal a f, x⟫ =
    (pos a (f 0) 0)⁻¹ * x 0 + (pos a (f 1) 1)⁻¹ * x 1 + (pos a (f 2) 2)⁻¹ * x 2 := by
  rw [inn]; rfl

theorem normal_corner (ha : ∀ i, 0 < a i) (f : Fin 3 → Bool) (v : Fin 3 × Bool) :
    ⟪normal a f, corner a v⟫ = (pos a (f v.1) v.1)⁻¹ * pos a v.2 v.1 := by
  obtain ⟨i, b⟩ := v
  rw [normal_inn]
  fin_cases i <;> simp [corner]

theorem ratio (ha : ∀ i, 0 < a i) (b c : Bool) (i : Fin 3) :
    (b = c → (pos a b i)⁻¹ * pos a c i = 1) ∧ (b ≠ c → (pos a b i)⁻¹ * pos a c i < 0) := by
  have := ha i
  have h2 := inv_pos.2 this
  constructor
  · rintro rfl; exact inv_mul_cancel₀ (pos_ne ha b i)
  · cases b <;> cases c <;> simp [pos] <;> assumption

/-- the sign pattern of a point -/
theorem signs (ha : ∀ i, 0 < a i) (x : E) : ∃ f : Fin 3 → Bool, ∀ i, 0 ≤ (pos a (f i) i)⁻¹ * x i := by
  refine ⟨fun i => decide (0 ≤ x i), fun i => ?_⟩
  have := inv_pos.2 (ha i)
  by_cases h : 0 ≤ x i
  · simp only [h, decide_true, pos, if_true]; positivity
  · simp only [h, decide_false, pos]; push Not at h
    simp; linarith

theorem rebuild (ha : ∀ i, 0 < a i) (f : Fin 3 → Bool) (x : E) :
    x = ((pos a (f 0) 0)⁻¹ * x 0) • corner a (0, f 0) + ((pos a (f 1) 1)⁻¹ * x 1) • corner a (1, f 1) +
      ((pos a (f 2) 2)⁻¹ * x 2) • corner a (2, f 2) := by
  have h := fun i => pos_ne ha (f i) i
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  ext i
  fin_cases i <;> simp [corner] <;> field_simp

/-- **The octahedron P(a₁,a₂,a₃)** as a solid. -/
noncomputable def P (ha : ∀ i, 0 < a i) : Realization octa where
  p := corner a
  a := normal a
  b _ := 1
  hull := by
    apply Subset.antisymm
    · refine convexHull_min ?_ ?_
      · rintro _ ⟨v, rfl⟩ f
        rw [normal_corner ha]
        by_cases h : f v.1 = v.2
        · exact ((ratio ha _ _ _).1 h).le
        · exact ((ratio ha _ _ _).2 h).le.trans zero_le_one
      · rw [setOf_forall]
        exact convex_iInter fun f => convex_halfSpace_le (innerₛₗ ℝ _).isLinear _
    · intro x hx
      obtain ⟨f, hf⟩ := signs ha x
      have h1 := hx f
      rw [normal_inn] at h1
      set l : Fin 3 → ℝ := fun i => (pos a (f i) i)⁻¹ * x i
      have cv := convex_convexHull ℝ (range (corner a))
      have mem : ∀ v, corner a v ∈ convexHull ℝ (range (corner a)) := fun v => subset_convexHull _ _ ⟨v, rfl⟩
      have z : (0:E) ∈ convexHull ℝ (range (corner a)) := by
        have p : 0 < 1 + a 0 := by linarith [ha 0]
        have := cv (mem (0, true)) (mem (0, false)) (a := 1 / (1 + a 0)) (b := a 0 / (1 + a 0))
          (by positivity) (div_nonneg (ha 0).le p.le) (by field_simp)
        convert this using 1
        ext i; fin_cases i <;> simp [corner, pos]; field_simp; ring
      have e : x = ∑ i : Fin 4, (![l 0, l 1, l 2, 1 - l 0 - l 1 - l 2] i) •
          (![corner a (0, f 0), corner a (1, f 1), corner a (2, f 2), 0] : Fin 4 → E) i := by
        rw [Fin.sum_univ_four]
        simp only [Matrix.cons_val, smul_zero, add_zero]
        exact rebuild ha f x
      rw [e]
      refine cv.sum_mem (fun i _ => ?_) ?_ fun i _ => ?_
      · fin_cases i
        · exact hf 0
        · exact hf 1
        · exact hf 2
        · change 0 ≤ 1 - l 0 - l 1 - l 2; simp only [l]; linarith
      · rw [Fin.sum_univ_four]; simp
      · fin_cases i
        · exact mem _
        · exact mem _
        · exact mem _
        · exact z
  inside := ⟨0, fun f => by simp⟩
  facet f := by
    refine ⟨(1/3 : ℝ) • corner a (0, f 0) + (1/3 : ℝ) • corner a (1, f 1) + (1/3 : ℝ) • corner a (2, f 2), ?_, fun g hg => ?_⟩
    · simp only [inner_add_right, inner_smul_right, normal_corner ha, (ratio ha _ _ _).1 rfl]; norm_num
    · simp only [inner_add_right, inner_smul_right, normal_corner ha]
      have le : ∀ i, (pos a (g i) i)⁻¹ * pos a (f i) i ≤ 1 := fun i => by
        by_cases h : g i = f i
        · exact ((ratio ha _ _ _).1 h).le
        · exact ((ratio ha _ _ _).2 h).le.trans zero_le_one
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hg
      have lt := (ratio ha _ _ i).2 hi
      have l0 := le 0; have l1 := le 1; have l2 := le 2
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at lt <;> linarith
  vertex v := by
    obtain ⟨i, b⟩ := v
    refine ⟨EuclideanSpace.single i (pos a b i)⁻¹, 1/2, ?_, ?_⟩
    · have := (ratio ha b b i).1 rfl
      simp only [corner, EuclideanSpace.inner_single_left, conj_trivial, PiLp.single_apply, if_true]
      rw [this]; norm_num
    · rintro ⟨j, c⟩ hw
      simp only [corner, EuclideanSpace.inner_single_left, conj_trivial, PiLp.single_apply]
      by_cases h : i = j
      · subst h
        have : b ≠ c := by rintro rfl; exact hw rfl
        rw [if_pos rfl]
        exact ((ratio ha b c i).2 this).trans (by norm_num)
      · rw [if_neg h, mul_zero]; norm_num
  inc_iff f v := by
    rw [normal_corner ha]
    by_cases h : f v.1 = v.2
    · exact ⟨fun _ => (ratio ha _ _ _).1 h, fun _ => h⟩
    · exact ⟨fun k => absurd k h, fun k => by have := (ratio ha _ _ v.1).2 h; rw [k] at this; norm_num at this⟩

theorem face_iff (ha : ∀ i, 0 < a i) (f : Fin 3 → Bool) (x : E) : x ∈ (P ha).face f ↔
    ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
      x = α • corner a (0, f 0) + β • corner a (1, f 1) + γ • corner a (2, f 2) := by
  rw [Realization.mem_face]
  change (∀ g, ⟪normal a g, x⟫ ≤ 1) ∧ ⟪normal a f, x⟫ = 1 ↔ _
  constructor
  · rintro ⟨h1, h2⟩
    have nn : ∀ i, 0 ≤ (pos a (f i) i)⁻¹ * x i := by
      intro i
      have k := h1 (Function.update f i (!f i))
      rw [normal_inn] at k h2
      have o : (pos a (!f i) i)⁻¹ * x i ≤ (pos a (f i) i)⁻¹ * x i := by
        fin_cases i <;> simp at k ⊢ <;> linarith
      have p := inv_pos.2 (ha i)
      cases e : f i <;> rw [e] at o <;> simp [pos] at o ⊢
      · by_contra c; push Not at c; have := mul_pos p c; linarith
      · by_contra c; push Not at c
        have : x i < 0 := by by_contra d; push Not at d; have := mul_nonneg p.le d; linarith
        linarith
    refine ⟨_, _, _, nn 0, nn 1, nn 2, ?_, rebuild ha f x⟩
    rw [normal_inn] at h2; exact h2
  · rintro ⟨α, β, γ, h0, h1, h2, e, rfl⟩
    have le : ∀ (g : Fin 3 → Bool) i, (pos a (g i) i)⁻¹ * pos a (f i) i ≤ 1 := fun g i => by
      by_cases h : g i = f i
      · exact ((ratio ha _ _ _).1 h).le
      · exact ((ratio ha _ _ _).2 h).le.trans zero_le_one
    constructor
    · intro g
      simp only [inner_add_right, inner_smul_right, normal_corner ha]
      have := mul_le_mul_of_nonneg_left (le g 0) h0
      have := mul_le_mul_of_nonneg_left (le g 1) h1
      have := mul_le_mul_of_nonneg_left (le g 2) h2
      linarith
    · simp only [inner_add_right, inner_smul_right, normal_corner ha, (ratio ha _ _ _).1 rfl]; linarith

/-! ### The centroid -/

/-- the standard simplex -/
def simplex : Set E := {y | (∀ i, 0 ≤ y i) ∧ y 0 + y 1 + y 2 ≤ 1}

theorem simplex_closed : IsClosed simplex := by
  have : simplex = (⋂ i, {y : E | 0 ≤ y i}) ∩ {y | y 0 + y 1 + y 2 ≤ 1} := by ext; simp [simplex]
  rw [this]
  exact (isClosed_iInter fun i => isClosed_le (f := fun _ : E => (0:ℝ)) (g := fun y : E => y i) continuous_const (by fun_prop)).inter
    (isClosed_le (f := fun y : E => y 0 + y 1 + y 2) (g := fun _ : E => (1:ℝ)) (by fun_prop) continuous_const)

theorem simplex_bounded : simplex ⊆ Metric.closedBall 0 1 := by
  rintro y ⟨h, h1⟩
  have h0 := h 0; have h1' := h 1; have h2 := h 2
  rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [mul_nonneg h0 h1', mul_nonneg h1' h2, mul_nonneg h0 h2]

theorem simplex_compact : IsCompact simplex :=
  (isCompact_closedBall _ _).of_isClosed_subset simplex_closed simplex_bounded

/-- the diagonal map -/
noncomputable def diag (q : Fin 3 → ℝ) : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap (Matrix.toLpLin 2 2 (Matrix.diagonal q))
theorem diag_apply (q : Fin 3 → ℝ) (x : E) (i : Fin 3) : diag q x i = q i * x i := by
  simp [diag, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
theorem diag_det (q : Fin 3 → ℝ) : (diag q).det = q 0 * q 1 * q 2 := by
  rw [ContinuousLinearMap.det]
  simp only [diag, LinearMap.coe_toContinuousLinearMap]
  rw [Matrix.toLpLin_eq_toLin, LinearMap.det_toLin, Matrix.det_diagonal, Fin.prod_univ_three]
end Octa
end Realize
