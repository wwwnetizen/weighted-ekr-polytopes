/-
  Weights and centroids of listed polytopes; Lemma 3.2 (count), Proposition 4.3 (3), (4), Corollary 8.7.
-/
import EKR.Frame
import EKR.SimplePolytopes
set_option linter.all false
set_option linter.deprecated false

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Real
namespace Realize
variable {F V : Type} {inc : F → V → Prop}

/-- An isometry of finite order that maps every vertex to a vertex fixes the centroid. -/
theorem Realization.fixed (R : Realization inc) (L : E ≃ₗᵢ[ℝ] E) (h : ∀ v, ∃ w, L (R.p v) = R.p w) (m : ℕ)
    (hm : ∀ x, (L^[m + 1]) x = x) : L R.centroid = R.centroid := by
  have sub : L '' R.body ⊆ R.body := by
    have := L.toLinearEquiv.toLinearMap.image_convexHull (range R.p)
    change L '' (convexHull ℝ (range R.p)) ⊆ convexHull ℝ (range R.p)
    have e : L '' (convexHull ℝ (range R.p)) = convexHull ℝ (L '' range R.p) := this
    rw [e]
    refine convexHull_mono ?_
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    obtain ⟨w, hw⟩ := h v; exact ⟨w, hw.symm⟩
  have it : ∀ j : ℕ, ∀ x ∈ R.body, (L^[j]) x ∈ R.body := by
    intro j; induction j with
    | zero => intro x hx; exact hx
    | succ j ih => intro x hx; rw [Function.iterate_succ_apply]; exact ih _ (sub ⟨x, hx, rfl⟩)
  have b : L '' R.body = R.body := by
    refine Subset.antisymm sub fun x hx => ⟨(L^[m]) x, it m x hx, ?_⟩
    rw [← Function.iterate_succ_apply' L m x]; exact hm x
  have e1 : ∫ x in R.body, x = L (∫ x in R.body, x) := by
    nth_rw 1 [← b]
    have : ∫ x in R.body, L x = L (∫ x in R.body, x) :=
      L.toContinuousLinearEquiv.integral_comp_comm (μ := volume.restrict R.body) (fun x : E => x)
    rw [← this]
    exact (L.measurePreserving.setIntegral_image_emb L.toMeasurableEquiv.measurableEmbedding _ _)
  rw [Realization.centroid, setAverage_eq, map_smul, ← e1]

/-- the cyclic change of coordinates -/
noncomputable def cyc : E ≃ₗᵢ[ℝ] E :=
  LinearIsometry.toLinearIsometryEquiv
    { toFun := fun x => !₂[x 1, x 2, x 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun a x => by ext i; fin_cases i <;> simp
      norm_map' := fun x => by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_three, Fin.sum_univ_three]
        change ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 + ‖x 0‖ ^ 2 = _
        ring } rfl
theorem cyc_apply (x : E) : cyc x = !₂[x 1, x 2, x 0] := rfl

/-- If the vertices are permuted by (x,y,z) ↦ (y,z,x) and by (x,y,z) ↦ (-x,-y,z), the centroid is 0. -/
theorem Realization.centroid_zero (R : Realization inc) (h1 : ∀ v, ∃ w, (!₂[R.p v 1, R.p v 2, R.p v 0] : E) = R.p w)
    (h2 : ∀ v, ∃ w, (!₂[-R.p v 0, -R.p v 1, R.p v 2] : E) = R.p w) : R.centroid = 0 := by
  have a := R.fixed cyc h1 2 (fun x => by ext i; fin_cases i <;> rfl)
  have b := R.fixed (rot (-1) 0 1 (by norm_num) (by norm_num)) (fun v => by
      obtain ⟨w, hw⟩ := h2 v
      refine ⟨w, ?_⟩
      rw [← hw, rot_apply]; ext i; fin_cases i <;> simp) 1 (fun x => by
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, rot_apply, id]
      ext i; fin_cases i <;> simp)
  rw [cyc_apply] at a
  rw [rot_apply] at b
  set c := R.centroid
  have a0 : c 1 = c 0 := congrArg (fun z : E => z 0) a
  have a1 : c 2 = c 1 := congrArg (fun z : E => z 1) a
  have b0 : -1 * c 0 - 0 * c 1 = c 0 := congrArg (fun z : E => z 0) b
  have c0 : c 0 = 0 := by linarith
  ext i; fin_cases i
  · exact c0
  · change c 1 = 0; rw [a0, c0]
  · change c 2 = 0; rw [a1, a0, c0]

namespace Frame
variable (D : Frame inc)

/-- A regular face, seen from 0: its weight is the one of Lemma 6.1. Here N is the squared
distance of the corners from 0, and M the inner product of two neighbouring corners. -/
theorem regular [Fintype F] [Nonempty F] [Finite V] (z0 : (0:E) ∈ convexHull ℝ (range D.p)) (f : F) {N M δ : ℝ}
    (h1 : ∀ i, ⟪D.q f i, D.q f i⟫ = N) (h2 : ∀ i, ⟪D.q f i, D.q f (i + 1)⟫ = M) (h3 : ∀ i, ⟪D.o f, D.q f i⟫ = δ)
    (h4 : M = Real.cos (2 * π / ((D.k f + 3 : ℕ) : ℝ)) * (N - δ) + δ) :
    (D.real z0).solid 0 f = Heavier.weight (√((N + M) / (2 * N))) (D.k f + 3) ∧
    0 < √((N + M) / (2 * N)) ∧ √((N + M) / (2 * N)) < 1 ∧
    Real.cos (π / ((D.k f + 3 : ℕ) : ℝ)) < √((N + M) / (2 * N)) := by
  set n := D.k f + 3 with hn
  have n0 : (3:ℝ) ≤ (n:ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
  have pp := Real.pi_pos
  set θ := π / (n:ℝ) with hθ
  have a0 : 0 < θ := by positivity
  have a1 : θ < π / 2 := div_lt_div_of_pos_left pp (by norm_num) (by linarith)
  have s0 := Real.sin_pos_of_pos_of_lt_pi a0 (by linarith)
  have c0 := Real.cos_pos_of_mem_Ioo (x := θ) ⟨by linarith, a1⟩
  have cs := Real.sin_sq_add_cos_sq θ
  have f1 : Real.cos (2 * π / (n:ℝ)) = 2 * Real.cos θ ^ 2 - 1 := by rw [mul_div_assoc, Real.cos_two_mul]
  rw [f1] at h4
  set c := Real.cos θ
  set s := Real.sin θ
  have oo : ⟪D.o f, D.o f⟫ = δ := by
    nth_rw 2 [o]
    rw [inner_sum]; simp only [inner_smul_right, h3]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_inv_cancel_left₀ (D.N0 f).ne']
  have o0 : D.o f ≠ 0 := by rintro z; have := D.ν_o f; rw [z, inner_zero_right] at this; exact zero_ne_one this
  have δ0 : 0 < δ := by rw [← oo, real_inner_self_eq_norm_sq]; positivity
  have dsq : ∀ i, det (D.o f) (D.q f i) (D.q f (i + 1)) ^ 2 = δ * (N - δ) ^ 2 * (2 * s * c) ^ 2 := by
    intro i
    rw [det_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, oo, h1, h1, h3, h2,
      real_inner_comm, h3, h4]
    linear_combination (-(4 * δ * (N - δ) ^ 2 * c ^ 2)) * cs
  have r0 : 0 < N - δ := by
    have a : 0 ≤ N - δ := by
      have : ⟪D.q f 0 - D.o f, D.q f 0 - D.o f⟫ = N - δ := by
        rw [inner_sub_left, inner_sub_right, inner_sub_right, h1, h3, oo, real_inner_comm, h3]; ring
      rw [← this]; exact real_inner_self_nonneg
    refine lt_of_le_of_ne a fun e => D.det_ne f 0 ?_
    have := dsq 0
    rw [← e] at this
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (by rw [this]; ring)
  have NN : 0 < N := by linarith
  set d := √δ with hd
  have d2 : d ^ 2 = δ := Real.sq_sqrt δ0.le
  have d0 : 0 < d := Real.sqrt_pos.2 δ0
  set r := √(N - δ) with hr
  have r2 : r ^ 2 = N - δ := Real.sq_sqrt r0.le
  have rp : 0 < r := Real.sqrt_pos.2 r0
  set L := √N with hL
  have L2 : L ^ 2 = N := Real.sq_sqrt NN.le
  have L0 : 0 < L := Real.sqrt_pos.2 NN
  have no : ‖D.o f‖ = d := by rw [hd, ← oo, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have nq : ∀ i, ‖D.q f i‖ = L := fun i => by rw [hL, ← h1 i, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have de : ∀ i, |det (D.o f) (D.q f i) (D.q f (i + 1))| = 2 * d * (r ^ 2 * s * c) := by
    intro i
    rw [← abs_of_pos (by positivity : 0 < 2 * d * (r ^ 2 * s * c))]
    apply (sq_eq_sq_iff_abs_eq_abs _ _).1
    rw [dsq, r2, ← d2]; ring
  have dn : ∀ i, den (D.o f) (D.q f i) (D.q f (i + 1)) = 2 * d * (r ^ 2 * c ^ 2 + d ^ 2 + d * L) := by
    intro i
    rw [den, no, nq, nq, h3, h2, real_inner_comm, h3, h4, r2, ← d2]
    linear_combination d * L2 
  have kk : (N + M) / (2 * N) = (d ^ 2 + r ^ 2 * c ^ 2) / L ^ 2 := by
    rw [L2, r2, d2, h4]; field_simp; ring
  have k1 : (N + M) / (2 * N) < 1 := by
    rw [div_lt_one (by linarith), h4]
    have : c ^ 2 < 1 := by nlinarith [pow_pos s0 2]
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [D.solid_fan z0, Finset.sum_congr rfl fun i _ => by rw [solid_angle (D.det_ne f i), dn, de], Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul, Heavier.weight, ← hn, ← hθ, kk]
    rw [Regular.angle_eq c0 s0 cs d0 rp L0 (by rw [L2, r2, d2]; ring) rfl rfl a0 a1]
    change (n:ℝ) * _ = _
    rw [show Real.cos θ = c from rfl]
    generalize Real.arccos (c / √((d ^ 2 + r ^ 2 * c ^ 2) / L ^ 2)) = A
    rw [hθ]; field_simp
  · rw [kk]; exact Real.sqrt_pos.2 (by positivity)
  · rw [Real.sqrt_lt' one_pos, one_pow]; exact k1
  · refine Real.lt_sqrt_of_sq_lt ?_
    rw [kk, lt_div_iff₀ (by positivity), L2, r2, d2]
    have : c ^ 2 < 1 := by nlinarith [pow_pos s0 2]
    nlinarith

/-! ### The centroid by cutting into tetrahedra -/

/-- the linear map with columns a, b, c -/
noncomputable def col (a b c : E) : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap (Matrix.toLpLin 2 2 (Matrix.of fun i j => (![a, b, c] j) i))
theorem col_apply (a b c y : E) : col a b c y = y 0 • a + y 1 • b + y 2 • c := by
  ext i
  simp only [col, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  simp; ring
theorem col_det (a b c : E) : (col a b c).det = det a b c := by
  rw [ContinuousLinearMap.det]
  simp only [col, LinearMap.coe_toContinuousLinearMap]
  rw [LinearMap.det_toLpLin, Matrix.det_fin_three, det, cr_inn]
  simp; ring

variable [Fintype F] [Nonempty F] [Finite V] (z0 : (0:E) ∈ convexHull ℝ (range D.p))

def tet (x : Σ f, ZMod (D.k f + 3)) : Set E :=
  col (D.o x.1) (D.q x.1 x.2) (D.q x.1 (x.2 + 1)) '' Octa.simplex

theorem body_tet : (D.real z0).body = ⋃ x, D.tet x := by
  ext x
  rw [mem_iUnion]
  constructor
  · intro h
    have hx := (D.real z0).mem_body.1 h
    obtain ⟨f, hf⟩ := Finite.exists_max fun f => ⟪D.ν f, x⟫
    obtain ⟨i, α, β, γ, a, b, c, e⟩ := D.fan f hf
    refine ⟨⟨f, i⟩, !₂[α, β, γ], ⟨?_, ?_⟩, ?_⟩
    · intro j; fin_cases j <;> assumption
    · have : ⟪D.ν f, x⟫ ≤ 1 := hx f
      rw [e] at this
      simp only [inner_add_right, inner_smul_right, D.ν_q, D.ν_o] at this
      change α + β + γ ≤ 1; linarith
    · rw [col_apply, e]; rfl
  · rintro ⟨⟨f, i⟩, y, ⟨h, h1⟩, rfl⟩
    rw [col_apply]
    exact in_hull (convex_convexHull _ _) z0 (D.o_hull f) (D.p_hull _) (D.p_hull _) (h 0) (h 1) (h 2) h1

/-- **Centroid formula**: if the vectors |det|·(o + q_i + q_{i+1}) sum to 0, so does the centroid. -/
theorem centroid_tet (h : ∑ x : Σ f, ZMod (D.k f + 3), |det (D.o x.1) (D.q x.1 x.2) (D.q x.1 (x.2 + 1))| •
    (D.o x.1 + D.q x.1 x.2 + D.q x.1 (x.2 + 1)) = 0) : (D.real z0).centroid = 0 := by
  have comp : ∀ x, IsCompact (D.tet x) := fun x => Octa.simplex_compact.image (col _ _ _).continuous
  -- two pieces overlap in a plane
  have dis : Pairwise (Function.onFun (AEDisjoint volume) D.tet) := by
    rintro ⟨f, i⟩ ⟨g, j⟩ ne
    by_cases fg : f = g
    · subst fg
      have ij : i ≠ j := fun h => ne (by rw [h])
      have nz : D.e f i - D.e f j ≠ 0 := by
        intro h
        have z := D.e_zero f i
        rw [sub_eq_zero.1 h] at z
        have a : i = j ∨ i = j + 1 := by by_contra c; exact (D.e_pos f j i c).ne' z.1
        have b : i + 1 = j ∨ i + 1 = j + 1 := by by_contra c; exact (D.e_pos f j _ c).ne' z.2
        have a := a.resolve_left ij
        rcases b with b | b
        · exact D.small f (m := 2) (by omega) (by omega) (by omega) (by push_cast; linear_combination b - a)
        · exact ij (add_right_cancel b)
      refine measure_mono_null ?_ (null_perp nz)
      rintro x ⟨⟨y, ⟨hy, -⟩, rfl⟩, ⟨w, ⟨hw, -⟩, e⟩⟩
      have a := D.e_fan f i j (α := y 0) (hy 1) (hy 2)
      have b := D.e_fan f j i (α := w 0) (hw 1) (hw 2)
      simp only [col_apply] at e
      rw [e] at b
      simp only [mem_setOf_eq, col_apply, inner_sub_left]; linarith
    · have nz : D.ν f - D.ν g ≠ 0 := by
        intro h
        obtain ⟨v, v1, v2⟩ := D.face f g (Ne.symm fg)
        exact v2 ((D.eq g v).2 (by rw [← sub_eq_zero.1 h]; exact (D.eq f v).1 v1))
      refine measure_mono_null ?_ (null_perp nz)
      rintro x ⟨⟨y, ⟨hy, -⟩, rfl⟩, ⟨w, ⟨hw, -⟩, e⟩⟩
      have a := D.fan_mem f i (hy 0) (hy 1) (hy 2) g
      have b := D.fan_mem g j (hw 0) (hw 1) (hw 2) f
      simp only [col_apply] at e
      rw [e] at b
      simp only [mem_setOf_eq, col_apply, inner_sub_left]; linarith
  have key : ∀ (i : Fin 3), ∫ x in (D.real z0).body, x i = 0 := by
    intro m
    rw [D.body_tet z0, integral_iUnion_ae (fun x => (comp x).measurableSet.nullMeasurableSet) dis, tsum_fintype]
    · have J : ∀ i : Fin 3, ∫ y in Octa.simplex, y i = volume.real Octa.simplex / 4 := fun i => by
        have := Octa.simplex_mean i; linarith
      have pc : ∀ x : Σ f, ZMod (D.k f + 3), ∫ z in D.tet x, z m = (volume.real Octa.simplex / 4) *
          (|det (D.o x.1) (D.q x.1 x.2) (D.q x.1 (x.2 + 1))| • (D.o x.1 + D.q x.1 x.2 + D.q x.1 (x.2 + 1))) m := by
        intro x
        rw [tet, integral_image_eq_integral_abs_det_fderiv_smul volume Octa.simplex_closed.measurableSet
          (f' := fun _ => col (D.o x.1) (D.q x.1 x.2) (D.q x.1 (x.2 + 1))) (fun y _ => (col _ _ _).hasFDerivAt.hasFDerivWithinAt)]
        · simp only [col_det, col_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          rw [integral_const_mul]
          have c : ∀ (j : Fin 3) (a : ℝ), IntegrableOn (fun y : E => y j * a) Octa.simplex volume := fun j a =>
            Octa.int_simplex _ (by fun_prop)
          have c01 : ∀ a b : ℝ, IntegrableOn (fun y : E => y 0 * a + y 1 * b) Octa.simplex volume := fun a b =>
            Octa.int_simplex _ (by fun_prop)
          rw [integral_add (c01 _ _) (c 2 _), integral_add (c 0 _) (c 1 _), integral_mul_const, integral_mul_const,
            integral_mul_const, J, J, J]; ring
        · intro y _ w _ hyw
          simp only [col_apply] at hyw
          have dn := D.det_ne x.1 x.2
          have t := cr_combo (D.o x.1) (D.q x.1 x.2) (D.q x.1 (x.2 + 1))
          obtain ⟨y1, y2, y3⟩ := t (y 0) (y 1) (y 2)
          obtain ⟨w1, w2, w3⟩ := t (w 0) (w 1) (w 2)
          rw [hyw] at y1 y2 y3
          ext i; fin_cases i
          · exact mul_right_cancel₀ dn (y1.symm.trans w1)
          · exact mul_right_cancel₀ dn (y2.symm.trans w2)
          · exact mul_right_cancel₀ dn (y3.symm.trans w3)
      rw [Finset.sum_congr rfl fun x _ => pc x, ← Finset.mul_sum]
      have := congrArg (EuclideanSpace.proj (𝕜 := ℝ) m) h
      rw [map_sum] at this
      have h' : ∑ x : Σ f, ZMod (D.k f + 3), (|det (D.o x.1) (D.q x.1 x.2) (D.q x.1 (x.2 + 1))| •
          (D.o x.1 + D.q x.1 x.2 + D.q x.1 (x.2 + 1))) m = 0 := this
      rw [h', mul_zero]
    · exact (by fun_prop : Continuous fun x : E => x m).continuousOn.integrableOn_compact (isCompact_iUnion comp)
  have int : IntegrableOn (fun x : E => x) (D.real z0).body volume :=
    continuousOn_id.integrableOn_compact (D.real z0).compact
  have : ∫ x in (D.real z0).body, x = 0 := by
    ext m
    have h := integral_inner (𝕜 := ℝ) int (EuclideanSpace.single m (1:ℝ))
    simp only [EuclideanSpace.inner_single_left, conj_trivial, one_mul] at h
    rw [← h, key]; rfl
  rw [Realization.centroid, setAverage_eq, this, smul_zero]
end Frame

/-! ### The remaining small statements -/

/-- **Corollary 8.7** -/
theorem Realization.classes [Fintype F] [DecidableEq F] [Finite V] [∀ f v, Decidable (inc f v)] (R : Realization inc) :
    ((∀ R' : Realization inc, ∃ v, Optimal inc R'.weight (Realize.star inc v)) ↔ Conformal inc) ∧
    ((∀ R' : Realization inc, ∀ v, ¬ Optimal inc R'.weight (Realize.star inc v)) ↔ ∀ v, ¬ Closed inc v) := by
  constructor
  · have := R.part_two
    constructor
    · intro h; by_contra c
      obtain ⟨R', hR'⟩ := this.2 c
      obtain ⟨v, hv⟩ := h R'; exact hR' v hv
    · intro h R'; by_contra c; push Not at c
      exact this.1 ⟨R', c⟩ h
  · constructor
    · intro h v hv
      obtain ⟨R', hR'⟩ := (R.part_one v).2 hv
      exact h R' v ((hR' _).2 rfl)
    · intro h R' v hv; exact h v (closed_of_optimal R'.weight_pos hv)

/-- **Corollary 8.7**, last part: for a simple polytope, conformal means that any faces which
pairwise share an edge have a common vertex (the dual boundary is flag). -/
theorem Realization.flag [Fintype F] [DecidableEq F] [Finite V] [Nonempty V] [∀ f v, Decidable (inc f v)] (R : Realization inc)
    (hs : Realization.Simple inc) : Conformal inc ↔
      ∀ K : Finset F, (∀ f ∈ K, ∀ g ∈ K, f ≠ g → Realization.Adj inc f g) → ∃ v, ∀ f ∈ K, inc f v := by
  have adj := (R.simple_types hs).1
  constructor
  · intro h K hK
    refine h K fun f hf g hg => ?_
    by_cases e : f = g
    · subst e
      by_contra c
      push Not at c
      -- a face without vertices does not exist
      obtain ⟨x, hx, hx'⟩ := R.facet f
      have xf : x ∈ R.face f := R.mem_face.2 ⟨fun g => by
        by_cases e : g = f
        · subst e; exact hx.le
        · exact (hx' g e).le, hx⟩
      have := R.face_lt (c := 0) (h := 0) (fun w hw => absurd hw (c w hw)) xf
      rw [inner_zero_left] at this; exact lt_irrefl _ this
    · exact (adj f g e).2 (hK f hf g hg e)
  · intro h K hK
    exact h K fun f hf g hg e => (adj f g e).1 (hK f hf g hg)

/-- **Proposition 4.3 (4)**: if both bases of a prism weigh the same (as in a right prism, by
reflection), the number of optimal families is even. -/
theorem Prism.even {n : ℕ} [NeZero n] {w : Fin 2 ⊕ ZMod n → ℝ} (hw : ∀ f, 0 < w f) (h : w (.inl 0) = w (.inl 1)) :
    Even {A | Optimal (Prism.inc n) w A}.ncard := by
  classical
  -- the reflection
  set σ : Fin 2 ⊕ ZMod n ≃ Fin 2 ⊕ ZMod n := Equiv.sumCongr (Equiv.swap 0 1) (Equiv.refl _) with hσ
  have σσ : ∀ f, σ (σ f) = f := by rintro (j | i) <;> simp [hσ]
  have wσ : ∀ f, w (σ f) = w f := by
    rintro (j | i)
    · rcases Prism.fin2 j with rfl | rfl <;> simp [hσ, h]
    · rfl
  have iσ : ∀ f v, Prism.inc n (σ f) (Equiv.swap 0 1 v.1, v.2) ↔ Prism.inc n f v := by
    rintro (j | i) ⟨j', k⟩
    · change Equiv.swap 0 1 j' = Equiv.swap 0 1 j ↔ j' = j
      exact (Equiv.swap (0 : Fin 2) 1).injective.eq_iff
    · exact Iff.rfl
  have im : ∀ A, Intersecting (Prism.inc n) A → Intersecting (Prism.inc n) (A.map σ.toEmbedding) := by
    intro A hA f hf g hg
    simp only [Finset.mem_map, Equiv.coe_toEmbedding] at hf hg
    obtain ⟨f, hf, rfl⟩ := hf; obtain ⟨g, hg, rfl⟩ := hg
    obtain ⟨v, a, b⟩ := hA f hf g hg
    exact ⟨_, (iσ f v).2 a, (iσ g v).2 b⟩
  have wm : ∀ A, wt w (A.map σ.toEmbedding) = wt w A := by
    intro A; rw [wt, Finset.sum_map]; exact Finset.sum_congr rfl fun f _ => wσ f
  have op : ∀ A, Optimal (Prism.inc n) w A → Optimal (Prism.inc n) w (A.map σ.toEmbedding) := fun A hA =>
    ⟨im A hA.1, fun B hB => by rw [wm]; exact hA.2 B hB⟩
  have base : ∀ A, Optimal (Prism.inc n) w A → (Sum.inl 0 ∈ A ↔ Sum.inl 1 ∉ A) := by
    intro A hA
    constructor
    · intro h0 h1
      obtain ⟨v, a, b⟩ := hA.1 _ h0 _ h1
      exact zero_ne_one ((a : v.1 = 0).symm.trans (b : v.1 = 1))
    · intro h1; by_contra h0
      have ins : Intersecting (Prism.inc n) (insert (Sum.inl 0) A) := by
        have side : ∀ g ∈ A, ∃ v, Prism.inc n (.inl 0) v ∧ Prism.inc n g v := by
          rintro (j | i) hg
          · rcases Prism.fin2 j with rfl | rfl
            · exact absurd hg h0
            · exact absurd hg h1
          · exact ⟨(0, i), rfl, Or.inl rfl⟩
        intro f hf g hg
        rcases Finset.mem_insert.1 hf with rfl | hf <;> rcases Finset.mem_insert.1 hg with rfl | hg
        · exact ⟨(0, 0), rfl, rfl⟩
        · exact side g hg
        · obtain ⟨v, a, b⟩ := side f hf; exact ⟨v, b, a⟩
        · exact hA.1 f hf g hg
      have := hA.2 _ ins
      rw [wt, wt, Finset.sum_insert h0] at this
      linarith [hw (.inl 0)]
  set S := Finset.univ.filter fun A => Optimal (Prism.inc n) w A with hS
  have card : {A | Optimal (Prism.inc n) w A}.ncard = S.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext; simp [hS]
  rw [card, ← Finset.card_filter_add_card_filter_not (s := S) (fun A => Sum.inl 0 ∈ A)]
  have : (S.filter fun A => Sum.inl 0 ∈ A).card = (S.filter fun A => ¬ Sum.inl 0 ∈ A).card := by
    have m0 : ∀ A : Finset (Fin 2 ⊕ ZMod n), Sum.inl 0 ∈ A.map σ.toEmbedding ↔ Sum.inl 1 ∈ A := by
      intro A; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨f, hf, e⟩
        have : f = Sum.inl 1 := by rw [← σσ f, e]; simp [hσ]
        rwa [← this]
      · intro h; exact ⟨_, h, by simp [hσ]⟩
    have mm : ∀ A : Finset (Fin 2 ⊕ ZMod n), (A.map σ.toEmbedding).map σ.toEmbedding = A := by
      intro A; ext f; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩; rw [σσ]; exact hg
      · intro h; exact ⟨σ f, ⟨f, h, rfl⟩, σσ f⟩
    refine Finset.card_bij' (fun A _ => A.map σ.toEmbedding) (fun A _ => A.map σ.toEmbedding) ?_ ?_ (fun A _ => mm A) (fun A _ => mm A)
    · intro A hA
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
      exact ⟨op A hA.1, by rw [m0]; exact (base A hA.1).1 hA.2⟩
    · intro A hA
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
      refine ⟨op A hA.1, ?_⟩
      rw [m0]; by_contra c; exact hA.2 ((base A hA.1).2 c)
  rw [this]; exact ⟨_, rfl⟩

/-- **Proposition 4.3 (3)**: for n ≥ 4 every star of the prism type is the only optimal family of
some realization. -/
theorem Prism.each {n : ℕ} [NeZero n] (hn : 4 ≤ n) (v : Fin 2 × ZMod n) :
    ∃ R : Realization (Prism.inc n), ∀ A, Optimal (Prism.inc n) R.weight A ↔ A = Realize.star (Prism.inc n) v := by
  have hn3 : 3 ≤ n := by omega
  set R := Prism.solid (n := n) hn3 one_pos one_pos
  refine (R.part_one v).2 fun B hB sub => ?_
  obtain ⟨w, hw⟩ : ∃ w, ∀ f ∈ B, Prism.inc n f w := General.prism_conformal hn B hB
  -- the star at v fits only into the star at v
  have e1 : v.1 = w.1 := by
    have m : (Sum.inl v.1 : Fin 2 ⊕ ZMod n) ∈ Realize.star (Prism.inc n) v := by
      simp only [Realize.star, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
    exact (hw _ (sub m) : w.1 = v.1).symm
  have e2 : v.2 = w.2 := by
    have m1 : (Sum.inr v.2 : Fin 2 ⊕ ZMod n) ∈ Realize.star (Prism.inc n) v := by
      simp only [Realize.star, Finset.mem_filter, Finset.mem_univ, true_and]; exact Or.inl rfl
    have m2 : (Sum.inr (v.2 - 1) : Fin 2 ⊕ ZMod n) ∈ Realize.star (Prism.inc n) v := by
      simp only [Realize.star, Finset.mem_filter, Finset.mem_univ, true_and]; exact Or.inr (by ring)
    have a : w.2 = v.2 ∨ w.2 = v.2 + 1 := hw _ (sub m1)
    have b : w.2 = v.2 - 1 ∨ w.2 = v.2 - 1 + 1 := hw _ (sub m2)
    rcases a with a | a
    · exact a.symm
    · rcases b with b | b
      · exact absurd (by push_cast; linear_combination b - a : ((2 : ℤ) : ZMod n) = 0) (Prism.ne_small hn3 (by omega) (by omega) (by omega))
      · rw [b]; ring
  have : w = v := Prod.ext e1.symm e2.symm
  subst this
  refine Finset.Subset.antisymm (fun f hf => ?_) sub
  simp only [Realize.star, Finset.mem_filter, Finset.mem_univ, true_and]; exact hw f hf
end Realize

namespace Solids
variable {F V : Type} [Fintype F] [DecidableEq F] {inc : F → V → Prop} {w : F → ℝ}

/-- **Lemma 3.2**, the count: with t tied pairs there are 2^t optimal families. Here T holds one
face of every tied pair. -/
theorem count_ties {s : F → F} (hs : Opposite inc s) (hw : ∀ f, 0 < w f) (T : Finset F)
    (h1 : ∀ f ∈ T, s f ≠ f ∧ w (s f) = w f ∧ s f ∉ T) (h2 : ∀ f, s f ≠ f → w (s f) = w f → f ∈ T ∨ s f ∈ T) :
    {A | Optimal inc w A}.ncard = 2 ^ T.card := by
  classical
  -- a family is fixed by what it takes from T
  set S := Finset.univ.filter fun A => Picks w s A with hS
  have e : {A | Optimal inc w A}.ncard = S.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext A; simp [hS, optimal_iff hs hw]
  rw [e, ← Finset.card_powerset]
  refine Finset.card_bij' (fun A _ => A ∩ T)
    (fun U _ => Finset.univ.filter fun f => s f = f ∨ (s f ≠ f ∧ (w (s f) < w f ∨ (w (s f) = w f ∧ (f ∈ U ∨ (f ∉ T ∧ s f ∉ U)))))) ?_ ?_ ?_ ?_
  · intro A _; exact Finset.mem_powerset.2 Finset.inter_subset_right
  · intro U hU
    have hU := Finset.mem_powerset.1 hU
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
    intro f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hs.invol]
    refine ⟨fun h => Or.inl h, fun h => ?_⟩
    have h' : f ≠ s f := Ne.symm h
    simp only [h, h', false_or, ne_eq, not_false_eq_true, true_and]
    constructor
    · rcases lt_trichotomy (w (s f)) (w f) with c | c | c
      · simp [c, c.not_gt, c.ne']
      · rcases h2 f h c with t | t
        · have t2 := (h1 f t).2.2
          have t3 : s f ∉ U := fun k => t2 (hU k)
          simp [c, t, t2, t3]
        · have t2 := (h1 _ t).2.2
          rw [hs.invol] at t2
          have t3 : f ∉ U := fun k => t2 (hU k)
          simp [c, t, t2, t3]
      · simp [c, c.not_gt, c.ne']
    · rintro (c | c)
      · exact c.le
      · exact c.1.le
  · intro A hA
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hA
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
    by_cases h : s f = f
    · simp [h, (hA f).1 h]
    · have p := (hA f).2 h
      have p' := (hA (s f)).2 (by rw [hs.invol]; exact Ne.symm h)
      rw [hs.invol] at p'
      simp only [h, false_or, ne_eq, not_false_eq_true, true_and]
      constructor
      · rintro (c | ⟨c, t | t⟩)
        · by_contra k
          have : s f ∈ A := by by_contra k'; exact k (p.1.2 k')
          linarith [p'.2 this]
        · exact t.1
        · have : s f ∈ T := (h2 f h c).resolve_left t.1
          rw [p.1]; exact fun k => t.2 ⟨k, this⟩
      · intro k
        rcases (p.2 k).lt_or_eq with c | c
        · exact Or.inl c
        · refine Or.inr ⟨c, ?_⟩
          by_cases t : f ∈ T
          · exact Or.inl ⟨k, t⟩
          · exact Or.inr ⟨t, fun k' => (p.1.1 k) k'.1⟩
  · intro U hU
    have hU := Finset.mem_powerset.1 hU
    ext f
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, t⟩
      obtain ⟨t1, t2, t3⟩ := h1 f t
      rcases a with a | ⟨-, a | ⟨-, a | a⟩⟩
      · exact absurd a t1
      · exact absurd t2 a.ne
      · exact a
      · exact absurd t a.1
    · intro k
      have t := hU k
      exact ⟨Or.inr ⟨(h1 f t).1, Or.inr ⟨(h1 f t).2.1, Or.inl k⟩⟩, t⟩
end Solids
