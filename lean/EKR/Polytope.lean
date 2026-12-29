/-
  Polytopes in space, their solid-angle weights, and recentring.
-/
import EKR.ProjectiveMap
set_option linter.all false
set_option linter.deprecated false

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace Realize

/-- A 3-polytope with vertices `p v` and facets `f`, given by ⟪a f, x⟫ ≤ b f, whose
vertex-facet incidences are `inc`. -/
structure Realization {F V : Type} (inc : F → V → Prop) where
  p : V → E
  a : F → E
  b : F → ℝ
  /-- the hull of the vertices is the set cut out by the half-spaces -/
  hull : convexHull ℝ (range p) = {x | ∀ f, ⟪a f, x⟫ ≤ b f}
  /-- it has an interior point -/
  inside : ∃ x, ∀ f, ⟪a f, x⟫ < b f
  /-- every facet has a point that is on no other facet -/
  facet : ∀ f, ∃ x, ⟪a f, x⟫ = b f ∧ ∀ g, g ≠ f → ⟪a g, x⟫ < b g
  /-- every vertex is cut off from the others by a plane -/
  vertex : ∀ v, ∃ (u : E) (h : ℝ), h < ⟪u, p v⟫ ∧ ∀ w, w ≠ v → ⟪u, p w⟫ < h
  /-- the incidences are the given ones -/
  inc_iff : ∀ f v, inc f v ↔ ⟪a f, p v⟫ = b f

variable {F V : Type} {inc : F → V → Prop}
namespace Realization
variable (R : Realization inc)

def body : Set E := convexHull ℝ (range R.p)
def face (f : F) : Set E := {x ∈ R.body | ⟪R.a f, x⟫ = R.b f}
/-- directions in which `f` is seen from `q` -/
def cone (q : E) (f : F) : Set E := {u | ∃ s : ℝ, 0 < s ∧ q + s • u ∈ R.face f}
/-- the solid angle of `f` at `q`, as a fraction of the full sphere -/
noncomputable def solid (q : E) (f : F) : ℝ :=
  volume.real (Metric.ball (0:E) 1 ∩ R.cone q f) / volume.real (Metric.ball (0:E) 1)
noncomputable def centroid : E := ⨍ x in R.body, x
/-- the weight of a face: its solid angle at the centroid -/
noncomputable def weight (f : F) : ℝ := R.solid R.centroid f

theorem mem_body {x : E} : x ∈ R.body ↔ ∀ f, ⟪R.a f, x⟫ ≤ R.b f := by
  rw [body, R.hull]; rfl
theorem mem_face {x : E} {f : F} : x ∈ R.face f ↔ (∀ g, ⟪R.a g, x⟫ ≤ R.b g) ∧ ⟪R.a f, x⟫ = R.b f := by
  rw [face, mem_setOf_eq, R.mem_body]
theorem compact [Finite V] : IsCompact R.body := (finite_range R.p).isCompact_convexHull ℝ
theorem convex : Convex ℝ R.body := convex_convexHull _ _
theorem mem_interior [Finite F] {q : E} (hq : ∀ f, ⟪R.a f, q⟫ < R.b f) : q ∈ interior R.body := by
  rw [_root_.mem_interior]
  refine ⟨{x | ∀ f, ⟪R.a f, x⟫ < R.b f}, fun x hx => R.mem_body.2 fun f => (hx f).le, ?_, hq⟩
  rw [setOf_forall]
  exact isOpen_iInter_of_finite fun f => isOpen_lt (by fun_prop) (by fun_prop)

/-- A direction in which no half-space ends is zero. -/
theorem recession [Finite V] {w : E} (hw : ∀ f, ⟪R.a f, w⟫ ≤ 0) : w = 0 := by
  obtain ⟨q, hq⟩ := R.inside
  obtain ⟨C, hC⟩ := R.compact.isBounded.exists_norm_le
  by_contra ne
  have n0 : 0 < ‖w‖ := norm_pos_iff.2 ne
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC q (R.mem_body.2 fun f => (hq f).le))
  set t := (2 * C + 1) / ‖w‖ with ht
  have t0 : 0 < t := by positivity
  have h1 := hC (q + t • w) (R.mem_body.2 fun f => by
    rw [inner_add_right, inner_smul_right]; nlinarith [hw f, hq f])
  have h2 := hC q (R.mem_body.2 fun f => (hq f).le)
  have h3 : ‖t • w‖ = 2 * C + 1 := by
    rw [norm_smul, Real.norm_of_nonneg t0.le, ht]; field_simp
  have : ‖t • w‖ ≤ ‖q + t • w‖ + ‖q‖ := by simpa using norm_sub_le (q + t • w) q
  linarith

/-- moving the solid by -q -/
noncomputable def shift (q : E) : Realization inc where
  p v := R.p v - q
  a := R.a
  b f := R.b f - ⟪R.a f, q⟫
  hull := by
    have : range (fun v => R.p v - q) = (fun x => -q + x) '' range R.p := by
      rw [← range_comp]; congr 1; ext v; simp [sub_eq_neg_add]
    rw [this]
    have h2 : convexHull ℝ ((fun x => -q + x) '' range R.p) = (fun x => -q + x) '' convexHull ℝ (range R.p) := by
      exact convexHull_vadd (𝕜 := ℝ) (-q) (range R.p)
    rw [h2, R.hull]
    ext x
    simp only [mem_image, mem_setOf_eq]
    constructor
    · rintro ⟨y, hy, rfl⟩ f
      rw [inner_add_right, inner_neg_right]; linarith [hy f]
    · intro h
      exact ⟨q + x, fun f => by rw [inner_add_right]; linarith [h f], by simp⟩
  inside := by
    obtain ⟨x, hx⟩ := R.inside
    exact ⟨x - q, fun f => by rw [inner_sub_right]; linarith [hx f]⟩
  facet f := by
    obtain ⟨x, hx, h⟩ := R.facet f
    exact ⟨x - q, by rw [inner_sub_right, hx], fun g hg => by rw [inner_sub_right]; linarith [h g hg]⟩
  vertex v := by
    obtain ⟨u, h, h1, h2⟩ := R.vertex v
    exact ⟨u, h - ⟪u, q⟫, by rw [inner_sub_right]; linarith,
      fun w hw => by rw [inner_sub_right]; linarith [h2 w hw]⟩
  inc_iff f v := by rw [R.inc_iff, inner_sub_right]; constructor <;> intro h <;> linarith

theorem shift_cone (q : E) (f : F) : (R.shift q).cone 0 f = R.cone q f := by
  ext u
  simp only [cone, mem_setOf_eq, mem_face, shift, zero_add, inner_add_right]
  constructor <;> rintro ⟨s, s0, h1, h2⟩ <;>
    exact ⟨s, s0, fun g => by linarith [h1 g], by linarith⟩

section projective
variable {R} {ξ : E}

/-- the projective map x ↦ x / (1 + ⟪ξ, x⟫) -/
noncomputable def proj (ξ x : E) : E := (1 + ⟪ξ, x⟫)⁻¹ • x

theorem inner_proj {x : E} (u : E) (h : ℝ) (hx : 0 < 1 + ⟪ξ, x⟫) :
    ⟪u + h • ξ, proj ξ x⟫ - h = (⟪u, x⟫ - h) / (1 + ⟪ξ, x⟫) := by
  rw [proj, inner_smul_right, inner_add_left, inner_smul_left]
  simp only [conj_trivial]; field_simp; ring

theorem proj_convex (S : Set E) (hS : Convex ℝ S) :
    Convex ℝ {x : E | 0 < 1 + ⟪ξ, x⟫ ∧ proj ξ x ∈ S} := by
  rintro x ⟨x1, x2⟩ y ⟨y1, y2⟩ α β ha hb hab
  have e : 1 + ⟪ξ, α • x + β • y⟫ = α * (1 + ⟪ξ, x⟫) + β * (1 + ⟪ξ, y⟫) := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]; linear_combination -hab
  have p : 0 < α * (1 + ⟪ξ, x⟫) + β * (1 + ⟪ξ, y⟫) := by
    rcases ha.eq_or_lt with h | h
    · have : β = 1 := by linarith
      subst h; subst this; simpa using y1
    · have := mul_pos h x1; have := mul_nonneg hb y1.le; linarith
  refine ⟨by rw [e]; exact p, ?_⟩
  have := hS x2 y2 (a := α * (1 + ⟪ξ, x⟫) / (α * (1 + ⟪ξ, x⟫) + β * (1 + ⟪ξ, y⟫)))
    (b := β * (1 + ⟪ξ, y⟫) / (α * (1 + ⟪ξ, x⟫) + β * (1 + ⟪ξ, y⟫)))
    (div_nonneg (mul_nonneg ha x1.le) p.le) (div_nonneg (mul_nonneg hb y1.le) p.le)
    (by rw [← add_div, div_self p.ne'])
  convert this using 1
  rw [proj, proj, proj, e, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 2 <;> field_simp

/-- undoing the projective map -/
theorem proj_inv {y : E} (hy : 0 < 1 - ⟪ξ, y⟫) :
    0 < 1 + ⟪ξ, (1 - ⟪ξ, y⟫)⁻¹ • y⟫ ∧ proj ξ ((1 - ⟪ξ, y⟫)⁻¹ • y) = y := by
  have e : 1 + ⟪ξ, (1 - ⟪ξ, y⟫)⁻¹ • y⟫ = (1 - ⟪ξ, y⟫)⁻¹ := by
    rw [inner_smul_right]; field_simp; ring
  refine ⟨by rw [e]; positivity, ?_⟩
  rw [proj, e, inv_inv, smul_smul, mul_inv_cancel₀ hy.ne', one_smul]

theorem denom_pos [Finite V] (hb : ∀ f, 0 < R.b f) {y : E}
    (hy : ∀ f, ⟪R.a f + R.b f • ξ, y⟫ ≤ R.b f) : 0 < 1 - ⟪ξ, y⟫ := by
  by_contra c
  push Not at c
  have : y = 0 := R.recession fun f => by
    have := hy f
    rw [inner_add_left, inner_smul_left] at this
    simp only [conj_trivial] at this
    nlinarith [hb f]
  subst this; simp at c; linarith

theorem mem_of_proj [Finite V] (hb : ∀ f, 0 < R.b f) {y : E}
    (hy : ∀ f, ⟪R.a f + R.b f • ξ, y⟫ ≤ R.b f) : (1 - ⟪ξ, y⟫)⁻¹ • y ∈ R.body := by
  have s0 := denom_pos hb hy
  rw [mem_body]
  intro f
  have := hy f
  rw [inner_add_left, inner_smul_left] at this
  simp only [conj_trivial] at this
  rw [inner_smul_right, inv_mul_le_iff₀ s0]
  linarith

variable (R) in
/-- the image of the solid under the projective map -/
noncomputable def projective [Finite V] (hb : ∀ f, 0 < R.b f) (hξ : ∀ x ∈ R.body, 0 < 1 + ⟪ξ, x⟫) :
    Realization inc where
  p v := proj ξ (R.p v)
  a f := R.a f + R.b f • ξ
  b := R.b
  hull := by
    have vb : ∀ v, R.p v ∈ R.body := fun v => subset_convexHull _ _ ⟨v, rfl⟩
    apply Subset.antisymm
    · refine convexHull_min ?_ ?_
      · rintro _ ⟨v, rfl⟩ f
        have := inner_proj (R.a f) (R.b f) (hξ _ (vb v))
        have h2 : (⟪R.a f, R.p v⟫ - R.b f) / (1 + ⟪ξ, R.p v⟫) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith [R.mem_body.1 (vb v) f]) (hξ _ (vb v)).le
        linarith
      · rw [setOf_forall]
        exact convex_iInter fun f => convex_halfSpace_le (innerₛₗ ℝ (R.a f + R.b f • ξ)).isLinear _
    · intro y hy
      have m := mem_of_proj hb hy
      have : R.body ⊆ {x : E | 0 < 1 + ⟪ξ, x⟫ ∧ proj ξ x ∈ convexHull ℝ (range fun v => proj ξ (R.p v))} :=
        convexHull_min (by rintro _ ⟨v, rfl⟩; exact ⟨hξ _ (vb v), subset_convexHull _ _ ⟨v, rfl⟩⟩)
          (proj_convex _ (convex_convexHull _ _))
      have := (this m).2
      rwa [(proj_inv (denom_pos hb hy)).2] at this
  inside := ⟨0, fun f => by simpa using hb f⟩
  facet f := by
    obtain ⟨x, hx, h⟩ := R.facet f
    have xb : x ∈ R.body := R.mem_body.2 fun g => by
      by_cases e : g = f
      · subst e; exact hx.le
      · exact (h g e).le
    refine ⟨proj ξ x, ?_, fun g hg => ?_⟩
    · have := inner_proj (R.a f) (R.b f) (hξ _ xb)
      rw [hx, sub_self, zero_div] at this; linarith
    · have := inner_proj (R.a g) (R.b g) (hξ _ xb)
      have h2 := div_neg_of_neg_of_pos (sub_neg.2 (h g hg)) (hξ _ xb)
      linarith
  vertex v := by
    have vb : ∀ v, R.p v ∈ R.body := fun v => subset_convexHull _ _ ⟨v, rfl⟩
    obtain ⟨u, h, h1, h2⟩ := R.vertex v
    refine ⟨u + h • ξ, h, ?_, fun w hw => ?_⟩
    · have := inner_proj u h (hξ _ (vb v))
      have h3 := div_pos (sub_pos.2 h1) (hξ _ (vb v))
      linarith
    · have := inner_proj u h (hξ _ (vb w))
      have h3 := div_neg_of_neg_of_pos (sub_neg.2 (h2 w hw)) (hξ _ (vb w))
      linarith
  inc_iff f v := by
    have vb : R.p v ∈ R.body := subset_convexHull _ _ ⟨v, rfl⟩
    have := inner_proj (R.a f) (R.b f) (hξ _ vb)
    rw [R.inc_iff, ← sub_eq_zero, ← sub_eq_zero (a := ⟪R.a f + R.b f • ξ, proj ξ (R.p v)⟫), this,
      div_eq_zero_iff]
    simp [(hξ _ vb).ne']

theorem projective_body [Finite V] (hb : ∀ f, 0 < R.b f) (hξ : ∀ x ∈ R.body, 0 < 1 + ⟪ξ, x⟫) :
    (R.projective hb hξ).body = proj ξ '' R.body := by
  ext y
  rw [mem_body]
  constructor
  · intro hy
    exact ⟨_, mem_of_proj hb hy, (proj_inv (denom_pos hb hy)).2⟩
  · rintro ⟨x, hx, rfl⟩ f
    have := inner_proj (R.a f) (R.b f) (hξ _ hx)
    have h2 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (R.mem_body.1 hx f)) (hξ _ hx).le
    change ⟪R.a f + R.b f • ξ, proj ξ x⟫ ≤ R.b f
    linarith

/-- The map keeps every ray from 0, so the faces are seen from 0 in the same directions. -/
theorem projective_cone [Finite V] (hb : ∀ f, 0 < R.b f) (hξ : ∀ x ∈ R.body, 0 < 1 + ⟪ξ, x⟫) (f : F) :
    (R.projective hb hξ).cone 0 f = R.cone 0 f := by
  ext u
  simp only [cone, mem_setOf_eq, zero_add]
  constructor
  · rintro ⟨s, s0, h⟩
    obtain ⟨h1, h2⟩ := (mem_face _).1 h
    have d := denom_pos hb h1
    have m := mem_of_proj hb h1
    refine ⟨(1 - ⟪ξ, s • u⟫)⁻¹ * s, by positivity, ?_⟩
    rw [← smul_smul]
    refine ⟨m, ?_⟩
    change ⟪R.a f + R.b f • ξ, s • u⟫ = R.b f at h2
    rw [inner_add_left, inner_smul_left] at h2
    simp only [conj_trivial] at h2
    rw [inner_smul_right (𝕜 := ℝ) (R.a f) (s • u), inv_mul_eq_iff_eq_mul₀ d.ne']
    linarith
  · rintro ⟨s, s0, h1, h2⟩
    have d := hξ _ h1
    refine ⟨(1 + ⟪ξ, s • u⟫)⁻¹ * s, by positivity, ?_⟩
    rw [← smul_smul]
    refine ⟨by rw [projective_body]; exact ⟨_, h1, rfl⟩, ?_⟩
    have := inner_proj (R.a f) (R.b f) d
    rw [h2, sub_self, zero_div] at this
    change ⟪R.a f + R.b f • ξ, proj ξ (s • u)⟫ = R.b f
    linarith
end projective

theorem proj_deriv (ξ : E) {x : E} (hx : 0 < 1 + ⟪ξ, x⟫) :
    HasFDerivAt (proj ξ) ((1 + ⟪ξ, x⟫)⁻¹ • ContinuousLinearMap.id ℝ E +
      ((-((1 + ⟪ξ, x⟫) ^ 2)⁻¹) • innerSL ℝ ξ).smulRight x) x := by
  have h1 : HasFDerivAt (fun x : E => 1 + ⟪ξ, x⟫) (innerSL ℝ ξ) x :=
    (innerSL ℝ ξ).hasFDerivAt.const_add 1
  have h2 := (hasDerivAt_inv hx.ne').comp_hasFDerivAt x h1
  exact h2.smul (hasFDerivAt_id x)

theorem proj_det (ξ : E) {x : E} (hx : 0 < 1 + ⟪ξ, x⟫) :
    ((1 + ⟪ξ, x⟫)⁻¹ • ContinuousLinearMap.id ℝ E +
      ((-((1 + ⟪ξ, x⟫) ^ 2)⁻¹) • innerSL ℝ ξ).smulRight x).det = ((1 + ⟪ξ, x⟫) ^ 4)⁻¹ := by
  set c := 1 + ⟪ξ, x⟫ with hc
  have e : (((c)⁻¹ • ContinuousLinearMap.id ℝ E + ((-((c) ^ 2)⁻¹) • innerSL ℝ ξ).smulRight x : E →L[ℝ] E) : E →ₗ[ℝ] E)
      = c⁻¹ • LinearMap.transvection ((-c⁻¹) • (innerSL ℝ ξ : E →ₗ[ℝ] ℝ)) x := by
    ext1 y
    simp [LinearMap.transvection.apply, smul_smul, smul_add]
    congr 1; field_simp
  rw [ContinuousLinearMap.det, e, LinearMap.det_smul, LinearMap.transvection.det]
  simp only [finrank_euclideanSpace, Fintype.card_fin, LinearMap.smul_apply, smul_eq_mul]
  have : (innerSL ℝ ξ : E →ₗ[ℝ] ℝ) x = c - 1 := by simp [hc]
  rw [this]; field_simp; ring

/-- Every point q inside a solid can be made the centroid, without changing the
solid angles seen from it or the combinatorial type. -/
theorem recentre [Finite F] [Finite V] {q : E} (hq : ∀ f, ⟪R.a f, q⟫ < R.b f) :
    ∃ R' : Realization inc, ∀ f, R'.weight f = R.solid q f := by
  set S := R.shift q with hS
  have hb : ∀ f, 0 < S.b f := fun f => sub_pos.2 (hq f)
  obtain ⟨ξ, hξ, h0⟩ := exists_xi S.compact S.convex (S.mem_interior fun f => by simpa using hb f)
  refine ⟨S.projective hb hξ, fun f => ?_⟩
  have cen : (S.projective hb hξ).centroid = 0 := by
    rw [centroid, projective_body, setAverage_eq,
      integral_image_eq_integral_abs_det_fderiv_smul volume S.compact.measurableSet
        (fun x hx => (proj_deriv ξ (hξ x hx)).hasFDerivWithinAt)]
    · have : ∫ x in S.body, |((1 + ⟪ξ, x⟫)⁻¹ • ContinuousLinearMap.id ℝ E +
          ((-((1 + ⟪ξ, x⟫) ^ 2)⁻¹) • innerSL ℝ ξ).smulRight x).det| • proj ξ x
          = ∫ x in S.body, ((1 + ⟪ξ, x⟫) ^ 5)⁻¹ • x := by
        refine setIntegral_congr_fun S.compact.measurableSet fun x hx => ?_
        have p := hξ x hx
        beta_reduce
        rw [proj_det ξ p, abs_of_pos (by positivity), proj, smul_smul]
        congr 1; field_simp
      rw [this, h0, smul_zero]
    · intro x hx y hy e
      have px := hξ x hx
      have py := hξ y hy
      have := congrArg (fun z => (1 - ⟪ξ, z⟫)⁻¹ • z) e
      have k : ∀ z : E, 0 < 1 + ⟪ξ, z⟫ → (1 - ⟪ξ, proj ξ z⟫)⁻¹ • proj ξ z = z := fun z hz => by
        have : 1 - ⟪ξ, proj ξ z⟫ = (1 + ⟪ξ, z⟫)⁻¹ := by
          rw [proj, inner_smul_right]; field_simp; ring
        rw [this, proj, inv_inv, smul_smul, mul_inv_cancel₀ hz.ne', one_smul]
      simpa only [k x px, k y py] using this
  rw [weight, cen, solid, solid, projective_cone, hS, shift_cone]
end Realization
end Realize
