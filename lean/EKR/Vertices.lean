/-
  Vertices, faces and the centroid.
-/
import EKR.Families
import EKR.Stretch
set_option linter.all false
set_option linter.deprecated false

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace Realize

/-- from x towards one of two points on different sides of a plane one meets the plane -/
theorem cross {u yp ym : E} {h : ℝ} (h1 : ⟪u, ym⟫ < h) (h2 : h < ⟪u, yp⟫) (x : E) :
    ∃ (s : ℝ) (y : E), 0 ≤ s ∧ s < 1 ∧ (y = yp ∨ y = ym) ∧ ⟪u, (1 - s) • x + s • y⟫ = h := by
  simp only [inner_add_right, inner_smul_right]
  rcases le_total ⟪u, x⟫ h with k | k
  · have d : 0 < ⟪u, yp⟫ - ⟪u, x⟫ := by linarith
    refine ⟨(h - ⟪u, x⟫) / (⟪u, yp⟫ - ⟪u, x⟫), yp, div_nonneg (by linarith) d.le,
      (div_lt_one d).2 (by linarith), Or.inl rfl, ?_⟩
    field_simp; ring
  · have d : 0 < ⟪u, x⟫ - ⟪u, ym⟫ := by linarith
    refine ⟨(⟪u, x⟫ - h) / (⟪u, x⟫ - ⟪u, ym⟫), ym, div_nonneg (by linarith) d.le,
      (div_lt_one d).2 (by linarith), Or.inr rfl, ?_⟩
    field_simp; ring

variable {F V : Type} {inc : F → V → Prop}
namespace Realization
variable (R : Realization inc)

theorem p_mem (v : V) : R.p v ∈ R.body := subset_convexHull _ _ ⟨v, rfl⟩
theorem le_b (f : F) (v : V) : ⟪R.a f, R.p v⟫ ≤ R.b f := R.mem_body.1 (R.p_mem v) f
theorem lt_b {f : F} {v : V} (h : ¬ inc f v) : ⟪R.a f, R.p v⟫ < R.b f :=
  lt_of_le_of_ne (R.le_b f v) fun e => h ((R.inc_iff f v).2 e)
theorem eq_b {f : F} {v : V} (h : inc f v) : ⟪R.a f, R.p v⟫ = R.b f := (R.inc_iff f v).1 h

/-- A strict bound at the vertices of a face holds on the face. -/
theorem face_lt {f : F} {c : E} {h : ℝ} (hw : ∀ w, inc f w → ⟪c, R.p w⟫ < h) {x : E}
    (hx : x ∈ R.face f) : ⟪c, x⟫ < h := by
  have cv : Convex ℝ {x : E | ⟪R.a f, x⟫ ≤ R.b f ∧ (⟪R.a f, x⟫ = R.b f → ⟪c, x⟫ < h)} := by
    rw [convex_iff_openSegment_subset]
    rintro x ⟨x1, x2⟩ y ⟨y1, y2⟩ _ ⟨α, β, ha, hb, hab, rfl⟩
    simp only [mem_setOf_eq, inner_add_right, inner_smul_right]
    have k1 := mul_nonneg ha.le (sub_nonneg.2 x1)
    have k2 := mul_nonneg hb.le (sub_nonneg.2 y1)
    have k3 : α * R.b f + β * R.b f = R.b f := by rw [← add_mul, hab, one_mul]
    refine ⟨by linarith, fun e => ?_⟩
    have z1 : α * (R.b f - ⟪R.a f, x⟫) = 0 := by linarith
    have z2 : β * (R.b f - ⟪R.a f, y⟫) = 0 := by linarith
    have w1 := x2 (by rcases mul_eq_zero.1 z1 with h | h <;> linarith)
    have w2 := y2 (by rcases mul_eq_zero.1 z2 with h | h <;> linarith)
    have := mul_lt_mul_of_pos_left w1 ha
    have := mul_lt_mul_of_pos_left w2 hb
    have : α * h + β * h = h := by rw [← add_mul, hab, one_mul]
    linarith
  have := convexHull_min (by
    rintro _ ⟨w, rfl⟩
    exact ⟨R.le_b f w, fun e => hw w ((R.inc_iff f w).2 e)⟩) cv hx.1
  exact this.2 hx.2

theorem a_ne (f : F) : R.a f ≠ 0 := by
  intro h
  obtain ⟨x, hx, -⟩ := R.facet f
  obtain ⟨q, hq⟩ := R.inside
  have := hq f
  rw [h, inner_zero_left] at hx this
  linarith

include R in
/-- every facet through v has a second vertex -/
theorem second [Finite F] {f : F} {v : V} (hv : inc f v) : ∃ w, inc f w ∧ w ≠ v := by
  by_contra c
  push Not at c
  obtain ⟨x, hx, hx'⟩ := R.facet f
  have xf : x ∈ R.face f := R.mem_face.2 ⟨fun g => by
    by_cases e : g = f
    · subst e; exact hx.le
    · exact (hx' g e).le, hx⟩
  have xv : x = R.p v := by
    refine ext_inner_left ℝ fun d => le_antisymm ?_ ?_
    · refine le_of_forall_gt fun h hh => R.face_lt (fun w hw => ?_) xf
      rw [c w hw]; exact hh
    · have : ⟪-d, x⟫ ≤ ⟪-d, R.p v⟫ := le_of_forall_gt fun h hh => R.face_lt (fun w hw => by
        rw [c w hw]; exact hh) xf
      rw [inner_neg_left, inner_neg_left] at this; linarith
  subst xv
  obtain ⟨u, h, h1, h2⟩ := R.vertex v
  obtain ⟨e, he, he1, -⟩ := perp (R.a f) 0
  have cv : R.body ⊆ {y | y = R.p v ∨ ⟪u, y⟫ < ⟪u, R.p v⟫} := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨w, rfl⟩
      by_cases k : w = v
      · left; rw [k]
      · right; linarith [h2 w k]
    · rw [convex_iff_openSegment_subset]
      rintro x hx y hy _ ⟨α, β, ha, hb, hab, rfl⟩
      simp only [mem_setOf_eq, inner_add_right, inner_smul_right] at hx hy ⊢
      have k3 : α * ⟪u, R.p v⟫ + β * ⟪u, R.p v⟫ = ⟪u, R.p v⟫ := by rw [← add_mul, hab, one_mul]
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · left; rw [← add_smul, hab, one_smul]
      · right; have := mul_lt_mul_of_pos_left hy hb; linarith
      · right; have := mul_lt_mul_of_pos_left hx ha; linarith
      · right; have := mul_lt_mul_of_pos_left hy hb; have := mul_lt_mul_of_pos_left hx ha; linarith
  have near : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ g, ⟪R.a g, R.p v + t • e⟫ ≤ R.b g ∧ ⟪R.a g, R.p v - t • e⟫ ≤ R.b g := by
    rw [eventually_all]
    intro g
    by_cases k : g = f
    · subst k
      refine Eventually.of_forall fun t => ?_
      have he2 : ⟪R.a g, e⟫ = 0 := by rw [real_inner_comm]; exact he1
      rw [inner_add_right, inner_sub_right, inner_smul_right, he2, hx]
      simp
    · have c1 : Continuous fun t : ℝ => ⟪R.a g, R.p v + t • e⟫ := by fun_prop
      have c2 : Continuous fun t : ℝ => ⟪R.a g, R.p v - t • e⟫ := by fun_prop
      have t1 := (c1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      have t2 := (c2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simp only [zero_smul, add_zero, sub_zero] at t1 t2
      filter_upwards [t1.eventually_lt_const (hx' g k), t2.eventually_lt_const (hx' g k)] with t a b
        using ⟨a.le, b.le⟩
  obtain ⟨t, ht, t0⟩ := (near.and (eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0))).exists
  have t0 : 0 < t := t0
  have ne : t • e ≠ 0 := smul_ne_zero t0.ne' (norm_ne_zero_iff.1 (by rw [he]; norm_num))
  have k1 := cv (R.mem_body.2 fun g => (ht g).1)
  have k2 := cv (R.mem_body.2 fun g => (ht g).2)
  simp only [mem_setOf_eq, add_eq_left, sub_eq_self, ne, false_or, inner_add_right, inner_sub_right] at k1 k2
  linarith

/-- The centroid is strictly inside. -/
theorem centroid_inside [Finite F] [Finite V] (f : F) : ⟪R.a f, R.centroid⟫ < R.b f := by
  obtain ⟨q, hq⟩ := R.inside
  have qi := R.mem_interior hq
  have V0 : 0 < volume.real R.body :=
    ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds _ (mem_interior_iff_mem_nhds.1 qi)).ne'
      R.compact.measure_lt_top.ne
  have int : IntegrableOn (fun x : E => x) R.body volume :=
    continuousOn_id.integrableOn_compact R.compact
  have e : ⟪R.a f, R.centroid⟫ = (volume.real R.body)⁻¹ * ∫ x in R.body, ⟪R.a f, x⟫ := by
    rw [centroid, setAverage_eq, inner_smul_right, ← integral_inner int]
  have i2 : IntegrableOn (fun x : E => R.b f - ⟪R.a f, x⟫) R.body volume :=
    ContinuousOn.integrableOn_compact R.compact (by fun_prop)
  have i3 : IntegrableOn (fun x : E => ⟪R.a f, x⟫) R.body volume :=
    ContinuousOn.integrableOn_compact R.compact (by fun_prop)
  have pos : 0 < ∫ x in R.body, (R.b f - ⟪R.a f, x⟫) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' R.compact.measurableSet).2 (Eventually.of_forall fun x hx =>
        sub_nonneg.2 (R.mem_body.1 hx f))) i2]
    refine Measure.measure_pos_of_mem_nhds (x := q) _ (inter_mem ?_ (mem_interior_iff_mem_nhds.1 qi))
    have : IsOpen {x : E | ⟪R.a f, x⟫ < R.b f} := isOpen_lt (by fun_prop) (by fun_prop)
    filter_upwards [this.mem_nhds (hq f)] with x hx
    exact (sub_pos.2 hx).ne'
  rw [integral_sub (by exact (continuousOn_const.integrableOn_compact R.compact)) i3] at pos
  simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, univ_inter, smul_eq_mul] at pos
  rw [e, inv_mul_lt_iff₀ V0]
  linarith

theorem solid_pos [Finite F] {q : E} (hq : ∀ f, ⟪R.a f, q⟫ < R.b f) (f : F) : 0 < R.solid q f := by
  obtain ⟨x, hx, hx'⟩ := R.facet f
  refine cone_pos (C := R.cone q f) (u := x - q) ?_ ?_
  · rintro t t0 u ⟨s, s0, hs⟩
    exact ⟨s / t, by positivity, by rwa [smul_smul, div_mul_cancel₀ _ t0.ne']⟩
  · have key : ∀ᶠ u in 𝓝 (x - q), 0 < ⟪R.a f, u⟫ ∧
        ∀ k, ⟪R.a k, u⟫ * (R.b f - ⟪R.a f, q⟫) ≤ ⟪R.a f, u⟫ * (R.b k - ⟪R.a k, q⟫) := by
      have d := sub_pos.2 (hq f)
      have c : ∀ a : E, Continuous fun u => ⟪a, u⟫ := fun a => by fun_prop
      refine (((c (R.a f)).tendsto _).eventually_const_lt (by rw [inner_sub_right, hx]; exact d)).and ?_
      rw [eventually_all]
      intro k
      by_cases e : k = f
      · subst e; exact Eventually.of_forall fun u => le_rfl
      · refine (Tendsto.eventually_lt (((c (R.a k)).tendsto _).mul_const _)
          (((c (R.a f)).tendsto _).mul_const _) ?_).mono fun u h => h.le
        rw [inner_sub_right, inner_sub_right, hx, mul_comm]
        exact mul_lt_mul_of_pos_left (by linarith [hx' k e]) d
    filter_upwards [key] with u hu using (R.cone_iff hq f).2 hu

theorem weight_pos [Finite F] [Finite V] (f : F) : 0 < R.weight f := R.solid_pos R.centroid_inside f

/-- Three different vertices are not on a line. -/
theorem not_collinear {v₁ v₂ v₃ : V} (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃) {α β : ℝ}
    (h : α • (R.p v₂ - R.p v₁) + β • (R.p v₃ - R.p v₁) = 0) : α = 0 ∧ β = 0 := by
  have key : ∀ u : E, α * (⟪u, R.p v₂⟫ - ⟪u, R.p v₁⟫) + β * (⟪u, R.p v₃⟫ - ⟪u, R.p v₁⟫) = 0 := by
    intro u
    have := congrArg (fun z => ⟪u, z⟫) h
    simpa only [inner_add_right, inner_smul_right, inner_sub_right, inner_zero_right] using this
  obtain ⟨u1, k1, a1, b1⟩ := R.vertex v₁
  obtain ⟨u2, k2, a2, b2⟩ := R.vertex v₂
  obtain ⟨u3, k3, a3, b3⟩ := R.vertex v₃
  have e1 := key u1; have e2 := key u2; have e3 := key u3
  have p1 : 0 < ⟪u1, R.p v₁⟫ - ⟪u1, R.p v₂⟫ := by linarith [b1 v₂ h12.symm]
  have p2 : 0 < ⟪u1, R.p v₁⟫ - ⟪u1, R.p v₃⟫ := by linarith [b1 v₃ h13.symm]
  have q1 : 0 < ⟪u2, R.p v₂⟫ - ⟪u2, R.p v₁⟫ := by linarith [b2 v₁ h12]
  have q2 : 0 < ⟪u2, R.p v₂⟫ - ⟪u2, R.p v₃⟫ := by linarith [b2 v₃ h23.symm]
  have r1 : 0 < ⟪u3, R.p v₃⟫ - ⟪u3, R.p v₁⟫ := by linarith [b3 v₁ h13]
  have r2 : 0 < ⟪u3, R.p v₃⟫ - ⟪u3, R.p v₂⟫ := by linarith [b3 v₂ h23]
  have f1 : α * (⟪u1, R.p v₁⟫ - ⟪u1, R.p v₂⟫) + β * (⟪u1, R.p v₁⟫ - ⟪u1, R.p v₃⟫) = 0 := by linarith
  have f2 : (α + β) * (⟪u2, R.p v₂⟫ - ⟪u2, R.p v₁⟫) = β * (⟪u2, R.p v₂⟫ - ⟪u2, R.p v₃⟫) := by linarith
  have f3 : (α + β) * (⟪u3, R.p v₃⟫ - ⟪u3, R.p v₁⟫) = α * (⟪u3, R.p v₃⟫ - ⟪u3, R.p v₂⟫) := by linarith
  have z : α = 0 := by
    rcases lt_trichotomy α 0 with a | a | a
    · exfalso
      have b0 : 0 < β := by
        by_contra c; push Not at c
        have := mul_neg_of_neg_of_pos a p1; have := mul_nonpos_of_nonpos_of_nonneg c p2.le; linarith
      have s1 : 0 < α + β := by
        by_contra c; push Not at c
        have := mul_pos b0 q2; have := mul_nonpos_of_nonpos_of_nonneg c q1.le; linarith
      have := mul_pos s1 r1; have := mul_neg_of_neg_of_pos a r2; linarith
    · exact a
    · exfalso
      have b0 : β < 0 := by
        by_contra c; push Not at c
        have := mul_pos a p1; have := mul_nonneg c p2.le; linarith
      have s1 : 0 < α + β := by
        by_contra c; push Not at c
        have := mul_pos a r2; have := mul_nonpos_of_nonpos_of_nonneg c r1.le; linarith
      have := mul_pos s1 q1; have := mul_neg_of_neg_of_pos b0 q2; linarith
  refine ⟨z, ?_⟩
  subst z
  rw [zero_mul, zero_add] at f1
  exact (mul_eq_zero.1 f1).resolve_right p2.ne'

include R in
/-- Two different facets share at most two vertices. -/
theorem share_two {f g : F} (ne : f ≠ g) (S : Finset V) (hS : ∀ v ∈ S, inc f v ∧ inc g v) :
    S.card ≤ 2 := by
  by_contra c
  push Not at c
  obtain ⟨v₁, v₂, v₃, m1, m2, m3, h12, h13, h23⟩ := Finset.two_lt_card_iff.1 c
  obtain ⟨n, hn, n1, n2⟩ := perp (R.p v₂ - R.p v₁) (R.p v₃ - R.p v₁)
  have sp := span3 (e₁ := R.p v₂ - R.p v₁) (e₂ := R.p v₃ - R.p v₁) (e₃ := n) (by
    intro α β γ h
    have g0 : γ = 0 := by
      have := congrArg (fun z => ⟪n, z⟫) h
      simpa only [inner_add_right, inner_smul_right, n1, n2, mul_zero, zero_add,
        real_inner_self_eq_norm_sq, hn, one_pow, mul_one, inner_zero_right] using this
    subst g0
    rw [zero_smul, add_zero] at h
    obtain ⟨a, b⟩ := R.not_collinear h12 h13 h23 h
    exact ⟨a, b, rfl⟩)
  have form : ∀ k, inc k v₁ → inc k v₂ → inc k v₃ → ∀ x, ∃ γ : ℝ, ⟪R.a k, x⟫ - R.b k = γ * ⟪R.a k, n⟫ ∧
      γ = ⟪n, x - R.p v₁⟫ := by
    intro k k1 k2 k3 x
    obtain ⟨α, β, γ, h⟩ := sp (x - R.p v₁)
    refine ⟨γ, ?_, ?_⟩
    · have := congrArg (fun z => ⟪R.a k, z⟫) h
      simp only [inner_add_right, inner_smul_right, inner_sub_right, R.eq_b k1, R.eq_b k2, R.eq_b k3] at this
      linarith
    · rw [h]
      simp [inner_add_right, inner_smul_right, n1, n2, hn]
  have ff := form f (hS _ m1).1 (hS _ m2).1 (hS _ m3).1
  have gg := form g (hS _ m1).2 (hS _ m2).2 (hS _ m3).2
  obtain ⟨x, hx, hx'⟩ := R.facet f
  obtain ⟨q, hq⟩ := R.inside
  obtain ⟨γ, a1, a2⟩ := ff x
  obtain ⟨γ', b1, b2⟩ := gg x
  obtain ⟨δ, c1, c2⟩ := ff q
  have := hx' g ne.symm
  have := hq f
  rw [hx, sub_self] at a1
  rcases mul_eq_zero.1 a1.symm with h | h
  · rw [b2, ← a2, h, zero_mul] at b1; linarith
  · rw [h, mul_zero] at c1; linarith
end Realization
end Realize
