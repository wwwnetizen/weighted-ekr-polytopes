/-
  Remark 8.9: Theorem 8.1 (1) in every dimension. This is the proof of `ProjectiveMap`, `Polytope`,
  `Stretch`, `Vertices` and `Realizations`, carried out in ℝ^dim. The definitions are the same as
  there, with 3 replaced by `dim`: facets, solid angles as shares of the unit ball, the centroid.
-/
import EKR.Families
import EKR.Polytope
set_option linter.all false
set_option linter.deprecated false

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace Realize.AnyDim
variable {dim : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin dim)

/-- a unit vector perpendicular to a given one -/
theorem perp1 (hd : 2 ≤ dim) (a : E) : ∃ n : E, ‖n‖ = 1 ∧ ⟪n, a⟫ = 0 := by
  have h : LinearMap.ker (innerₛₗ ℝ a) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp; omega)
  obtain ⟨x, hx, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have h1 : ⟪a, x⟫ = 0 := by simpa using hx
  refine ⟨(‖x‖)⁻¹ • x, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 x0)]
  · rw [inner_smul_left, real_inner_comm, h1, mul_zero]

/-- a line has measure zero -/
theorem null_line (hd : 2 ≤ dim) (x : E) : volume (Submodule.span ℝ {x} : Set E) = 0 := by
  refine Measure.addHaar_submodule _ _ fun h => ?_
  have h1 : Module.finrank ℝ (Submodule.span ℝ ({x} : Set E)) ≤ 1 := by
    have := finrank_span_finset_le_card (R := ℝ) ({x} : Finset E)
    rwa [Finset.coe_singleton, Finset.card_singleton] at this
  rw [h, finrank_top] at h1
  simp at h1; omega


/-- A lower bound: if 1+⟪ξ,·⟫ is positive on K and equals ε ≤ 1 at a point of K then the
integral of (1+⟪ξ,x⟫)^(-(dim+1)) is at least vol K / (ε (1+M)^4). -/
theorem lower {K : Set E} (hK : IsCompact K) (hc : Convex ℝ K) {ξ x₀ : E} (hx₀ : x₀ ∈ K)
    (pos : ∀ x ∈ K, 0 < 1 + ⟪ξ, x⟫) {M : ℝ} (hM : ∀ x ∈ K, ⟪ξ, x - x₀⟫ ≤ M)
    (hε : 1 + ⟪ξ, x₀⟫ ≤ 1) :
    volume.real K ≤ (1 + ⟪ξ, x₀⟫) * (1 + M) ^ (dim + 1) * ∫ x in K, ((1 + ⟪ξ, x⟫) ^ (dim + 1))⁻¹ := by
  set ε := 1 + ⟪ξ, x₀⟫ with hεd
  have e0 : 0 < ε := pos _ hx₀
  have M0 : 0 ≤ M := by simpa using hM _ hx₀
  have cont : ContinuousOn (fun x : E => ((1 + ⟪ξ, x⟫) ^ (dim + 1))⁻¹) K :=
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
  have vS : volume.real S = ε ^ dim * volume.real K := by
    rw [hS, measureReal_def, Measure.addHaar_image_homothety, ENNReal.toReal_mul, measureReal_def,
      ENNReal.toReal_ofReal (abs_nonneg _)]
    simp [abs_of_pos e0]
  have h1 : volume.real S * ((ε * (1 + M)) ^ (dim + 1))⁻¹ ≤ ∫ x in S, ((1 + ⟪ξ, x⟫) ^ (dim + 1))⁻¹ := by
    have : ∫ _ in S, ((ε * (1 + M)) ^ (dim + 1))⁻¹ = volume.real S * ((ε * (1 + M)) ^ (dim + 1))⁻¹ := by
      simp
    rw [← this]
    refine setIntegral_mono_on (by simp [Sm.measure_lt_top]) (int.mono_set SK) Sm.measurableSet ?_
    rintro y ⟨x, hx, rfl⟩
    have p1 := pos _ (SK ⟨x, hx, rfl⟩)
    refine inv_anti₀ (pow_pos p1 _) (pow_le_pow_left₀ p1.le ?_ _)
    rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, inner_add_right, inner_smul_right]
    nlinarith [hM x hx]
  have h2 : ∫ x in S, ((1 + ⟪ξ, x⟫) ^ (dim + 1))⁻¹ ≤ ∫ x in K, ((1 + ⟪ξ, x⟫) ^ (dim + 1))⁻¹ :=
    setIntegral_mono_set int
      ((ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall fun x hx => by have := pos x hx; positivity))
      (HasSubset.Subset.eventuallyLE SK)
  have h3 := h1.trans h2
  rw [vS] at h3
  have q : 0 < 1 + M := by linarith
  calc volume.real K = ε * (1 + M) ^ (dim + 1) * (ε ^ dim * volume.real K * ((ε * (1 + M)) ^ (dim + 1))⁻¹) := by
        rw [mul_pow, pow_succ ε]; field_simp
    _ ≤ _ := by gcongr

/-- For a convex body K with 0 inside there is ξ with 1+⟪ξ,x⟫ > 0 on K for which the
integral of (1+⟪ξ,x⟫)^(-5) x over K vanishes. -/
theorem exists_xi {K : Set E} (hK : IsCompact K) (hc : Convex ℝ K) (h0 : (0:E) ∈ interior K) :
    ∃ ξ : E, (∀ x ∈ K, 0 < 1 + ⟪ξ, x⟫) ∧ ∫ x in K, ((1 + ⟪ξ, x⟫) ^ (dim + 2))⁻¹ • x = 0 := by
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
  set δ := ((1 + M) ^ (dim + 1))⁻¹ with hδ
  have δ0 : 0 < δ := by positivity
  have δ1 : δ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  set G : E → ℝ := fun ξ => ∫ x in K, ((1 + ⟪ξ, x⟫) ^ (dim + 1))⁻¹ with hG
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
      have : (1 + ⟪ξ, x⟫) * (1 + M) ^ (dim + 1) * G ξ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by have := h x hx; positivity) c
      linarith
    have : (1 + ⟪ξ, x⟫) * (1 + M) ^ (dim + 1) < 1 := by
      calc _ < δ * (1 + M) ^ (dim + 1) := by gcongr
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
    refine continuousOn_of_dominated (bound := fun _ => (δ ^ (dim + 1))⁻¹) ?_ ?_ (continuousOn_const.integrableOn_compact hK) ?_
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
  have intg : IntegrableOn (fun x : E => ((1 + ⟪ξ, x⟫) ^ (dim + 2))⁻¹ • x) K volume :=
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
    (F := fun s x => ((1 + ⟪ξ + s • h, x⟫) ^ (dim + 1))⁻¹)
    (F' := fun s x => -((dim:ℝ) + 1) * (((1 + ⟪ξ + s • h, x⟫) ^ (dim + 2))⁻¹ * ⟪h, x⟫)) (x₀ := (0:ℝ))
    (s := Metric.ball 0 s₀) (bound := fun _ => ((dim:ℝ) + 1) * (((δ / 2) ^ (dim + 2))⁻¹ * (‖h‖ * C)))
    (Metric.ball_mem_nhds _ s0)
    (Eventually.of_forall fun s => Measurable.aestronglyMeasurable (by fun_prop))
    (by
      have : ContinuousOn (fun x : E => ((1 + ⟪ξ + (0:ℝ) • h, x⟫) ^ (dim + 1))⁻¹) K :=
        ContinuousOn.inv₀ (by fun_prop) fun x hx => pow_ne_zero _ (by
          have := hpos x hx; simp only [zero_smul, add_zero]; exact this.ne')
      exact this.integrableOn_compact hK)
    (Measurable.aestronglyMeasurable (by fun_prop))
    ((ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall fun x hx s hs' => by
      have a := near s hs' x hx
      have p : 0 < 1 + ⟪ξ + s • h, x⟫ := by linarith
      have a1 : |⟪h, x⟫| ≤ ‖h‖ * C := (abs_real_inner_le_norm _ _).trans (by gcongr; exact hC x hx)
      rw [norm_mul, norm_mul, Real.norm_eq_abs ⟪h, x⟫, Real.norm_of_nonneg (by positivity : 0 ≤ ((1 + ⟪ξ + s • h, x⟫) ^ (dim + 2))⁻¹)]
      have : ‖(-((dim:ℝ) + 1))‖ = (dim:ℝ) + 1 := by rw [norm_neg, Real.norm_of_nonneg (by positivity)]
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
      convert (d1.pow (dim + 1)).inv (pow_ne_zero _ p.ne') using 1
      simp only [Pi.pow_apply, Nat.add_sub_cancel]
      push_cast
      field_simp
      ring))
  have lm : IsLocalMin (fun s : ℝ => ∫ x in K, ((1 + ⟪ξ + s • h, x⟫) ^ (dim + 1))⁻¹) 0 := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) s0] with s hs'
    have := glob (ξ + s • h) fun x hx => by have := near s hs' x hx; linarith
    simpa [hG] using this
  have := lm.hasDerivAt_eq_zero key.2
  rw [integral_const_mul] at this
  simp only [zero_smul, add_zero] at this
  simp only [inner_smul_right]
  exact (mul_eq_zero.1 this).resolve_left (neg_ne_zero.2 (by positivity))


variable (dim) in
/-- A polytope in dimension `dim` with vertices `p v` and facets `f`, given by ⟪a f, x⟫ ≤ b f, whose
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
variable (R : Realization dim inc)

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
noncomputable def shift (q : E) : Realization dim inc where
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
variable {R} {ξ : EuclideanSpace ℝ (Fin dim)}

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
    Realization dim inc where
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
      ((-((1 + ⟪ξ, x⟫) ^ 2)⁻¹) • innerSL ℝ ξ).smulRight x).det = ((1 + ⟪ξ, x⟫) ^ (dim + 1))⁻¹ := by
  set c := 1 + ⟪ξ, x⟫ with hc
  have e : (((c)⁻¹ • ContinuousLinearMap.id ℝ E + ((-((c) ^ 2)⁻¹) • innerSL ℝ ξ).smulRight x : E →L[ℝ] E) : E →ₗ[ℝ] E)
      = c⁻¹ • LinearMap.transvection ((-c⁻¹) • (innerSL ℝ ξ : E →ₗ[ℝ] ℝ)) x := by
    ext1 y
    simp [LinearMap.transvection.apply, smul_smul, smul_add]
    congr 1; field_simp
  rw [ContinuousLinearMap.det, e, LinearMap.det_smul, LinearMap.transvection.det]
  simp only [finrank_euclideanSpace, Fintype.card_fin, LinearMap.smul_apply, smul_eq_mul]
  have : (innerSL ℝ ξ : E →ₗ[ℝ] ℝ) x = c - 1 := by simp [hc]
  rw [this]
  have k : 1 + -c⁻¹ * (c - 1) = c⁻¹ := by field_simp; ring
  rw [k, inv_pow, pow_succ, mul_inv]

/-- Every point q inside a solid can be made the centroid, without changing the
solid angles seen from it or the combinatorial type. -/
theorem recentre [Finite F] [Finite V] {q : E} (hq : ∀ f, ⟪R.a f, q⟫ < R.b f) :
    ∃ R' : Realization dim inc, ∀ f, R'.weight f = R.solid q f := by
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
          = ∫ x in S.body, ((1 + ⟪ξ, x⟫) ^ (dim + 2))⁻¹ • x := by
        refine setIntegral_congr_fun S.compact.measurableSet fun x hx => ?_
        have p := hξ x hx
        beta_reduce
        rw [proj_det ξ p, abs_of_pos (by positivity), proj, smul_smul]
        congr 1; field_simp; ring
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
/-- the stretch by c in the direction n -/
noncomputable def str (n : E) (c : ℝ) (x : E) : E := x + ((c - 1) * ⟪n, x⟫) • n

theorem inner_str (n a x : E) (c : ℝ) : ⟪a, str n c x⟫ = ⟪a, x⟫ + (c - 1) * ⟪n, x⟫ * ⟪a, n⟫ := by
  rw [str, inner_add_right, inner_smul_right]
theorem str_inner (n a x : E) (c : ℝ) : ⟪str n c a, x⟫ = ⟪a, str n c x⟫ := by
  rw [real_inner_comm, inner_str, inner_str, real_inner_comm a x, real_inner_comm n x, real_inner_comm n a]; ring
theorem str_str {n : E} (hn : ‖n‖ = 1) {c d : ℝ} (h : c * d = 1) (x : E) : str n c (str n d x) = x := by
  rw [str, inner_str, real_inner_self_eq_norm_sq, hn, str, add_assoc, ← add_smul]
  have : (d - 1) * ⟪n, x⟫ + (c - 1) * (⟪n, x⟫ + (d - 1) * ⟪n, x⟫ * 1 ^ 2) = 0 := by
    linear_combination ⟪n, x⟫ * h
  rw [this, zero_smul, add_zero]
theorem str_add (n x y : E) (c : ℝ) : str n c (x + y) = str n c x + str n c y := by
  simp only [str, inner_add_right]; module
theorem str_smul (n x : E) (s c : ℝ) : str n c (s • x) = s • str n c x := by
  simp only [str, inner_smul_right]; module

variable {F V : Type} {inc : F → V → Prop}
namespace Realization
variable (R : Realization dim inc)

/-- the solid stretched by d = 1/c in the direction n -/
noncomputable def stretch {n : E} (hn : ‖n‖ = 1) {c d : ℝ} (h : c * d = 1) : Realization dim inc where
  p v := str n d (R.p v)
  a f := str n c (R.a f)
  b := R.b
  hull := by
    have h' : d * c = 1 := by rw [mul_comm]; exact h
    let L : E →ₗ[ℝ] E := ⟨⟨str n d, fun x y => str_add n x y d⟩, fun s x => str_smul n x s d⟩
    have e : range (fun v => str n d (R.p v)) = L '' range R.p := by rw [← range_comp]; rfl
    rw [e, ← L.image_convexHull, R.hull]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩ f
      change ⟪str n c (R.a f), str n d y⟫ ≤ _
      rw [str_inner, str_str hn h]; exact hy f
    · intro hx
      exact ⟨str n c x, fun f => by rw [← str_inner]; exact hx f, str_str hn h' x⟩
  inside := by
    obtain ⟨x, hx⟩ := R.inside
    exact ⟨str n d x, fun f => by rw [str_inner, str_str hn h]; exact hx f⟩
  facet f := by
    obtain ⟨x, hx, k⟩ := R.facet f
    exact ⟨str n d x, by rw [str_inner, str_str hn h]; exact hx,
      fun g hg => by rw [str_inner, str_str hn h]; exact k g hg⟩
  vertex v := by
    obtain ⟨u, k, h1, h2⟩ := R.vertex v
    exact ⟨str n c u, k, by rw [str_inner, str_str hn h]; exact h1,
      fun w hw => by rw [str_inner, str_str hn h]; exact h2 w hw⟩
  inc_iff f v := by rw [str_inner, str_str hn h]; exact R.inc_iff f v

theorem stretch_cone {n : E} (hn : ‖n‖ = 1) {c d : ℝ} (h : c * d = 1) (q : E) (f : F) :
    (R.stretch hn h).cone (str n d q) f = {u | str n c u ∈ R.cone q f} := by
  have k : ∀ (s : ℝ) (u a : E), ⟪str n c a, str n d q + s • u⟫ = ⟪a, q + s • str n c u⟫ := by
    intro s u a
    rw [str_inner, str_add, str_str hn h, str_smul]
  ext u
  simp only [cone, mem_setOf_eq, mem_face, stretch, k]

/-- the slack of facet k at the point q₀ + εH n -/
noncomputable def slack (n q₀ : E) (H : ℝ) (k : F) (ε : ℝ) : ℝ := R.b k - ⟪R.a k, q₀⟫ - ε * H * ⟪R.a k, n⟫

/-- directions that the stretch by 1/ε sends f to, seen from q₀ + εH n -/
def seen (n q₀ : E) (H ε : ℝ) (f : F) : Set E :=
  {u | 0 < ⟪R.a f, str n ε u⟫ ∧ ∀ k, ⟪R.a k, str n ε u⟫ * R.slack n q₀ H f ε ≤
    ⟪R.a f, str n ε u⟫ * R.slack n q₀ H k ε}
noncomputable def W (n q₀ : E) (H ε : ℝ) (f : F) : ℝ :=
  volume.real (Metric.ball (0:E) 1 ∩ R.seen n q₀ H ε f) / volume.real (Metric.ball (0:E) 1)
/-- directions that see f for all small ε -/
def lim (n q₀ : E) (H : ℝ) (f : F) : Set E := {u | ∀ᶠ ε in 𝓝[>] (0:ℝ), u ∈ R.seen n q₀ H ε f}
noncomputable def limW (n q₀ : E) (H : ℝ) (f : F) : ℝ :=
  volume.real (Metric.ball (0:E) 1 ∩ R.lim n q₀ H f) / volume.real (Metric.ball (0:E) 1)

theorem cone_iff {q u : E} (hq : ∀ f, ⟪R.a f, q⟫ < R.b f) (f : F) :
    u ∈ R.cone q f ↔ 0 < ⟪R.a f, u⟫ ∧
      ∀ k, ⟪R.a k, u⟫ * (R.b f - ⟪R.a f, q⟫) ≤ ⟪R.a f, u⟫ * (R.b k - ⟪R.a k, q⟫) := by
  simp only [cone, mem_setOf_eq, mem_face, inner_add_right, inner_smul_right]
  have d := sub_pos.2 (hq f)
  constructor
  · rintro ⟨s, s0, h1, h2⟩
    have e : s * ⟪R.a f, u⟫ = R.b f - ⟪R.a f, q⟫ := by linarith
    have p : 0 < ⟪R.a f, u⟫ := by
      by_contra c
      push Not at c
      nlinarith
    refine ⟨p, fun k => ?_⟩
    rw [← e]
    nlinarith [h1 k]
  · rintro ⟨p, h⟩
    refine ⟨(R.b f - ⟪R.a f, q⟫) / ⟪R.a f, u⟫, by positivity, fun k => ?_, by field_simp; ring⟩
    have := h k
    have : (R.b f - ⟪R.a f, q⟫) / ⟪R.a f, u⟫ * ⟪R.a k, u⟫ ≤ R.b k - ⟪R.a k, q⟫ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ p]; linarith
    linarith

/-- For small ε the numbers W are the weights of an actual realization. -/
theorem exists_weight [Finite F] [Finite V] {n q₀ : E} (hn : ‖n‖ = 1) {H ε : ℝ} (hε : 0 < ε)
    (hs : ∀ k, 0 < R.slack n q₀ H k ε) :
    ∃ R' : Realization dim inc, ∀ f, R'.weight f = R.W n q₀ H ε f := by
  have h : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
  set q := q₀ + (ε * H) • n with hq
  have sl : ∀ k, R.b k - ⟪R.a k, q⟫ = R.slack n q₀ H k ε := by
    intro k; rw [hq, inner_add_right, inner_smul_right, slack]; ring
  have hq' : ∀ f, ⟪R.a f, q⟫ < R.b f := fun f => by have := hs f; rw [← sl] at this; linarith
  obtain ⟨R', hR'⟩ := (R.stretch hn h).recentre (q := str n ε⁻¹ q) (fun f => by
    change ⟪str n ε (R.a f), _⟫ < R.b f
    rw [str_inner, str_str hn h]; exact hq' f)
  refine ⟨R', fun f => ?_⟩
  rw [hR', solid, stretch_cone, W]
  congr 3
  ext u
  simp only [mem_setOf_eq, seen]
  rw [R.cone_iff hq']
  simp only [sl]

theorem evt (a b c : ℝ) : (∀ᶠ ε in 𝓝[>] (0:ℝ), a + b * ε + c * ε ^ 2 ≤ 0) ∨
    (∀ᶠ ε in 𝓝[>] (0:ℝ), ¬ a + b * ε + c * ε ^ 2 ≤ 0) := by
  have T : ∀ x y z : ℝ, Tendsto (fun ε : ℝ => x + y * ε + z * ε ^ 2) (𝓝[>] 0) (𝓝 x) := by
    intro x y z
    have : Continuous fun ε : ℝ => x + y * ε + z * ε ^ 2 := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have pos : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := eventually_mem_nhdsWithin
  rcases lt_trichotomy a 0 with h | h | h
  · left; filter_upwards [(T a b c).eventually_lt_const h] with ε hε using hε.le
  · subst h
    rcases lt_trichotomy b 0 with h | h | h
    · left; filter_upwards [(T b c 0).eventually_lt_const h, pos] with ε hε p; nlinarith
    · subst h
      rcases le_or_gt c 0 with h | h
      · left; filter_upwards with ε; nlinarith [sq_nonneg ε]
      · right; filter_upwards [pos] with ε p; have := mul_pos h (pow_pos p 2); linarith
    · right; filter_upwards [(T b c 0).eventually_const_lt h, pos] with ε hε p; nlinarith
  · right; filter_upwards [(T a b c).eventually_const_lt h] with ε hε using not_le.2 hε

theorem seen_stable [Finite F] (n q₀ : E) (H : ℝ) (f : F) (u : E) :
    (∀ᶠ ε in 𝓝[>] (0:ℝ), u ∈ R.seen n q₀ H ε f) ∨ (∀ᶠ ε in 𝓝[>] (0:ℝ), u ∉ R.seen n q₀ H ε f) := by
  have h1 := evt (⟪R.a f, u⟫ - ⟪n, u⟫ * ⟪R.a f, n⟫) (⟪n, u⟫ * ⟪R.a f, n⟫) 0
  have e1 : ∀ ε, ⟪R.a f, str n ε u⟫ = ⟪R.a f, u⟫ - ⟪n, u⟫ * ⟪R.a f, n⟫ + ⟪n, u⟫ * ⟪R.a f, n⟫ * ε + 0 * ε ^ 2 := by
    intro ε; rw [inner_str]; ring
  simp only [← e1] at h1
  have h2 : ∀ k, (∀ᶠ ε in 𝓝[>] (0:ℝ), ⟪R.a k, str n ε u⟫ * R.slack n q₀ H f ε ≤
      ⟪R.a f, str n ε u⟫ * R.slack n q₀ H k ε) ∨ (∀ᶠ ε in 𝓝[>] (0:ℝ), ¬ ⟪R.a k, str n ε u⟫ * R.slack n q₀ H f ε ≤
      ⟪R.a f, str n ε u⟫ * R.slack n q₀ H k ε) := by
    intro k
    set A := ⟪R.a f, u⟫ - ⟪n, u⟫ * ⟪R.a f, n⟫
    set B := ⟪n, u⟫ * ⟪R.a f, n⟫
    set A' := ⟪R.a k, u⟫ - ⟪n, u⟫ * ⟪R.a k, n⟫
    set B' := ⟪n, u⟫ * ⟪R.a k, n⟫
    set D := R.b f - ⟪R.a f, q₀⟫
    set D' := R.b k - ⟪R.a k, q₀⟫
    have := evt (A' * D - A * D') (B' * D - A' * (H * ⟪R.a f, n⟫) - B * D' + A * (H * ⟪R.a k, n⟫))
      (- B' * (H * ⟪R.a f, n⟫) + B * (H * ⟪R.a k, n⟫))
    have e : ∀ ε, (⟪R.a k, str n ε u⟫ * R.slack n q₀ H f ε ≤ ⟪R.a f, str n ε u⟫ * R.slack n q₀ H k ε) ↔
        A' * D - A * D' + (B' * D - A' * (H * ⟪R.a f, n⟫) - B * D' + A * (H * ⟪R.a k, n⟫)) * ε +
        (- B' * (H * ⟪R.a f, n⟫) + B * (H * ⟪R.a k, n⟫)) * ε ^ 2 ≤ 0 := by
      intro ε
      rw [← sub_nonpos, inner_str, inner_str, slack, slack]
      apply iff_of_eq; congr 1; ring
    simpa only [e] using this
  rcases h1 with h1 | h1
  · right; filter_upwards [h1] with ε hε h using absurd h.1 (not_lt.2 hε)
  · by_cases c : ∀ k, ∀ᶠ ε in 𝓝[>] (0:ℝ), ⟪R.a k, str n ε u⟫ * R.slack n q₀ H f ε ≤
      ⟪R.a f, str n ε u⟫ * R.slack n q₀ H k ε
    · left; filter_upwards [h1, eventually_all.2 c] with ε a b using ⟨not_le.1 a, b⟩
    · push Not at c
      obtain ⟨k, hk⟩ := c
      right
      have := (h2 k).resolve_left (by simpa using hk)
      filter_upwards [this] with ε hε h using hε (h.2 k)

theorem seen_measurable [Finite F] (n q₀ : E) (H ε : ℝ) (f : F) : MeasurableSet (R.seen n q₀ H ε f) := by
  have c : ∀ a : E, Continuous fun u => ⟪a, str n ε u⟫ := by
    intro a; unfold str; fun_prop
  refine MeasurableSet.inter (isOpen_lt continuous_const (c _)).measurableSet ?_
  change MeasurableSet {u | ∀ k, _}
  rw [setOf_forall]
  exact (isClosed_iInter fun k => isClosed_le ((c _).mul continuous_const)
    ((c _).mul continuous_const)).measurableSet

theorem tendsto_W [Finite F] (n q₀ : E) (H : ℝ) (f : F) :
    Tendsto (fun ε => R.W n q₀ H ε f) (𝓝[>] 0) (𝓝 (R.limW n q₀ H f)) := by
  unfold W limW
  refine Tendsto.div_const ?_ _
  have fin : volume (Metric.ball (0:E) 1) ≠ ⊤ := measure_ball_lt_top.ne
  refine (ENNReal.tendsto_toReal (measure_ne_top_of_subset inter_subset_left fin)).comp ?_
  refine tendsto_measure_of_tendsto_indicator (𝓝[>] (0:ℝ))
    (fun ε => measurableSet_ball.inter (R.seen_measurable n q₀ H ε f))
    measurableSet_ball fin (Eventually.of_forall fun ε => inter_subset_left) ?_
  refine fun u => ?_
  rcases R.seen_stable n q₀ H f u with h | h
  · filter_upwards [h] with ε hε
    simp only [mem_inter_iff, hε, and_true, lim, mem_setOf_eq, h]
  · filter_upwards [h] with ε hε
    have : ¬ ∀ᶠ ε in 𝓝[>] (0:ℝ), u ∈ R.seen n q₀ H ε f := fun h' => by
      obtain ⟨ε, a, b⟩ := (h.and h').exists
      exact a b
    simp only [mem_inter_iff, hε, and_false, lim, mem_setOf_eq, this]

theorem W_nonneg (n q₀ : E) (H ε : ℝ) (f : F) : 0 ≤ R.W n q₀ H ε f := by unfold W; positivity

theorem ball_pos : 0 < volume.real (Metric.ball (0:E) 1) :=
  ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne

/-- A cone that contains a neighbourhood of one of its directions has positive measure. -/
theorem cone_pos {C : Set E} (hC : ∀ t : ℝ, 0 < t → ∀ u ∈ C, t • u ∈ C) {u : E} (hu : C ∈ 𝓝 u) :
    0 < volume.real (Metric.ball (0:E) 1 ∩ C) / volume.real (Metric.ball (0:E) 1) := by
  refine div_pos (ENNReal.toReal_pos ?_ (measure_ne_top_of_subset inter_subset_left measure_ball_lt_top.ne)) ball_pos
  set t := (‖u‖ + 1)⁻¹ with ht
  have t0 : 0 < t := by positivity
  have h1 : C ∈ 𝓝 (t • u) := by
    have c : Tendsto (fun x : E => t⁻¹ • x) (𝓝 (t • u)) (𝓝 u) := by
      have : Continuous fun x : E => t⁻¹ • x := by fun_prop
      have := this.tendsto (t • u)
      rwa [smul_smul, inv_mul_cancel₀ t0.ne', one_smul] at this
    filter_upwards [c hu] with x hx
    have := hC t t0 _ hx
    rwa [smul_smul, mul_inv_cancel₀ t0.ne', one_smul] at this
  have h2 : Metric.ball (0:E) 1 ∈ 𝓝 (t • u) := Metric.isOpen_ball.mem_nhds (by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg t0.le, ht, inv_mul_lt_iff₀ (by positivity)]
    linarith)
  exact (Measure.measure_pos_of_mem_nhds _ (inter_mem h2 h1)).ne'

theorem limW_pos {n q₀ : E} {H : ℝ} {f : F} {u : E} (hu : R.lim n q₀ H f ∈ 𝓝 u) :
    0 < R.limW n q₀ H f := by
  refine cone_pos (fun t t0 u hu => ?_) hu
  simp only [lim, mem_setOf_eq] at hu ⊢
  filter_upwards [hu] with ε h
  refine ⟨?_, fun k => ?_⟩
  · rw [str_smul, inner_smul_right]; exact mul_pos t0 h.1
  · rw [str_smul, inner_smul_right, inner_smul_right, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.2 k) t0.le

theorem limW_zero {n q₀ : E} {H : ℝ} {f : F} (h : volume (R.lim n q₀ H f) = 0) :
    R.limW n q₀ H f = 0 := by
  rw [limW, measureReal_def, measure_mono_null inter_subset_right h]; simp

/-- the part of u perpendicular to n -/
noncomputable def hor (n u : E) : E := u - ⟪n, u⟫ • n
theorem str_eq (n u : E) (ε : ℝ) : str n ε u = hor n u + (ε * ⟪n, u⟫) • n := by
  unfold str hor; module

/-- A direction in the limit set of f points, within the plane, at a point of f. -/
theorem lim_ray [Finite V] {n q₀ : E} {H : ℝ} {f : F}
    (hf : ⟪R.a f, q₀⟫ < R.b f) {u : E} (hu : u ∈ R.lim n q₀ H f) :
    hor n u = 0 ∨ ∃ s : ℝ, 0 < s ∧ q₀ + s • hor n u ∈ R.face f := by
  have T : ∀ k, Tendsto (fun ε => ⟪R.a k, str n ε u⟫) (𝓝[>] (0:ℝ)) (𝓝 ⟪R.a k, hor n u⟫) := by
    intro k
    have : Continuous fun ε : ℝ => ⟪R.a k, str n ε u⟫ := by unfold str; fun_prop
    have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [str_eq] using this
  have S : ∀ k, Tendsto (fun ε => R.slack n q₀ H k ε) (𝓝[>] (0:ℝ)) (𝓝 (R.b k - ⟪R.a k, q₀⟫)) := by
    intro k
    have : Continuous fun ε : ℝ => R.slack n q₀ H k ε := by unfold slack; fun_prop
    have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [slack] using this
  have h0 : 0 ≤ ⟪R.a f, hor n u⟫ := ge_of_tendsto (T f) (by filter_upwards [hu] with ε h using h.1.le)
  have h1 : ∀ k, ⟪R.a k, hor n u⟫ * (R.b f - ⟪R.a f, q₀⟫) ≤ ⟪R.a f, hor n u⟫ * (R.b k - ⟪R.a k, q₀⟫) :=
    fun k => le_of_tendsto_of_tendsto ((T k).mul (S f)) ((T f).mul (S k))
      (by filter_upwards [hu] with ε h using h.2 k)
  have d := sub_pos.2 hf
  rcases h0.eq_or_lt with h | h
  · left
    refine R.recession fun k => ?_
    have := h1 k
    rw [← h, zero_mul] at this
    by_contra c; push Not at c
    nlinarith
  · right
    refine ⟨(R.b f - ⟪R.a f, q₀⟫) / ⟪R.a f, hor n u⟫, by positivity, R.mem_face.2 ⟨fun k => ?_, ?_⟩⟩
    · rw [inner_add_right, inner_smul_right, div_mul_eq_mul_div]
      have : (R.b f - ⟪R.a f, q₀⟫) * ⟪R.a k, hor n u⟫ / ⟪R.a f, hor n u⟫ ≤ R.b k - ⟪R.a k, q₀⟫ := by
        rw [div_le_iff₀ h]; linarith [h1 k]
      linarith
    · rw [inner_add_right, inner_smul_right, div_mul_cancel₀ _ h.ne']; ring
end Realization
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
variable (R : Realization dim inc)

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
theorem second (hd : 2 ≤ dim) [Finite F] {f : F} {v : V} (hv : inc f v) : ∃ w, inc f w ∧ w ≠ v := by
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
  obtain ⟨e, he, he1⟩ := perp1 hd (R.a f)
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

end Realization
variable {F V : Type} [Fintype F] [DecidableEq F] [Finite V] {inc : F → V → Prop}
  [∀ f v, Decidable (inc f v)]
namespace Realization
variable (R : Realization dim inc)

theorem hor_eq {n u : E} (h : ⟪n, u⟫ = 0) : hor n u = u := by simp [hor, h]
theorem inner_hor {n : E} (hn : ‖n‖ = 1) (u : E) : ⟪n, hor n u⟫ = 0 := by
  rw [hor, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hn]; ring
theorem hor_cont (n : E) : Continuous (hor n) := by unfold hor; fun_prop

omit [Finite V] in
/-- a facet that alone contains the point of the plane in direction u keeps a neighbourhood of u -/
theorem lim_nhds {n q₀ u : E} (hq : ∀ k, ⟪R.a k, q₀⟫ < R.b k) (hu : ⟪n, u⟫ = 0) {f : F}
    (h1 : ⟪R.a f, q₀ + u⟫ = R.b f) (h2 : ∀ k, k ≠ f → ⟪R.a k, q₀ + u⟫ < R.b k) :
    R.lim n q₀ 0 f ∈ 𝓝 u := by
  have c : ∀ k, Continuous fun x : E => ⟪R.a k, hor n x⟫ := fun k => by
    have := hor_cont n; fun_prop
  have d := sub_pos.2 (hq f)
  rw [inner_add_right] at h1
  have key : ∀ᶠ x in 𝓝 u, 0 < ⟪R.a f, hor n x⟫ ∧ ∀ k, k ≠ f →
      ⟪R.a k, hor n x⟫ * (R.b f - ⟪R.a f, q₀⟫) < ⟪R.a f, hor n x⟫ * (R.b k - ⟪R.a k, q₀⟫) := by
    refine (((c f).tendsto u).eventually_const_lt (by rw [hor_eq hu]; linarith)).and ?_
    rw [eventually_all]; intro k
    by_cases e : k = f
    · exact Eventually.of_forall fun x h => absurd e h
    · have := h2 k e
      rw [inner_add_right] at this
      refine (Tendsto.eventually_lt (((c k).tendsto u).mul_const _) (((c f).tendsto u).mul_const _) ?_).mono
        fun x h _ => h
      rw [hor_eq hu, show ⟪R.a f, u⟫ = R.b f - ⟪R.a f, q₀⟫ by linarith, mul_comm]
      exact mul_lt_mul_of_pos_left (by linarith) d
  filter_upwards [key] with x hx
  have T : ∀ k, Tendsto (fun ε => ⟪R.a k, str n ε x⟫) (𝓝[>] (0:ℝ)) (𝓝 ⟪R.a k, hor n x⟫) := by
    intro k
    have : Continuous fun ε : ℝ => ⟪R.a k, str n ε x⟫ := by unfold str; fun_prop
    have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [str_eq] using this
  have ev : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ k, ⟪R.a k, str n ε x⟫ * R.slack n q₀ 0 f ε ≤
      ⟪R.a f, str n ε x⟫ * R.slack n q₀ 0 k ε := by
    rw [eventually_all]; intro k
    by_cases e : k = f
    · subst e; exact Eventually.of_forall fun _ => le_rfl
    · have sl : ∀ k ε, R.slack n q₀ 0 k ε = R.b k - ⟪R.a k, q₀⟫ := by intro k ε; simp [slack]
      simp only [sl]
      exact (((T k).mul_const _).eventually_lt ((T f).mul_const _) (hx.2 k e)).mono fun _ h => h.le
  filter_upwards [(T f).eventually_const_lt hx.1, ev] with ε a b using ⟨a, b⟩

include R in
/-- **Remark 8.9**, that is, Theorem 8.1 (1) in every dimension d ≥ 2 (`dim` is d): some realization has the star at v as its only optimal family exactly
when the star cannot be enlarged. -/
theorem part_one (hd : 2 ≤ dim) (v : V) :
    (∃ R' : Realization dim inc, ∀ A, Optimal inc R'.weight A ↔ A = star inc v) ↔ Closed inc v := by
  constructor
  · rintro ⟨R', h⟩
    exact closed_of_optimal R'.weight_pos ((h _).2 rfl)
  intro hcl
  obtain ⟨u, h, u1, u2⟩ := R.vertex v
  obtain ⟨q, hq⟩ := R.inside
  -- a second vertex
  have hV : ∃ w, w ≠ v := by
    by_contra c
    push Not at c
    have : R.body = {R.p v} := by
      have : range R.p = {R.p v} := by
        ext x; constructor
        · rintro ⟨w, rfl⟩; rw [c w]; rfl
        · rintro rfl; exact ⟨v, rfl⟩
      rw [body, this, convexHull_singleton]
    have qi := R.mem_interior hq
    haveI _nt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
    rw [this, interior_singleton] at qi
    exact qi
  obtain ⟨w, hw⟩ := hV
  have une : u ≠ 0 := by
    rintro rfl
    have := u2 w hw
    rw [inner_zero_left] at this u1
    linarith
  have un : 0 < ‖u‖ := norm_pos_iff.2 une
  set n := (‖u‖)⁻¹ • u with hnd
  have hn : ‖n‖ = 1 := by rw [hnd, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ un.ne']
  have nu : ∀ x, ⟪u, x⟫ = 0 → ⟪n, x⟫ = 0 := fun x hx => by
    rw [hnd, inner_smul_left, hx, mul_zero]
  have un' : ∀ x, ⟪n, x⟫ = 0 → ⟪u, x⟫ = 0 := fun x hx => by
    rw [hnd, inner_smul_left] at hx
    exact (mul_eq_zero.1 hx).resolve_left (by simpa using une)
  -- an interior point on the plane
  obtain ⟨s, y, s0, s1, hy, hs⟩ := cross (u2 w hw) u1 q
  set q₀ := (1 - s) • q + s • y with hq₀
  have hq0 : ∀ k, ⟪R.a k, q₀⟫ < R.b k := by
    intro k
    have : ⟪R.a k, y⟫ ≤ R.b k := by rcases hy with rfl | rfl <;> exact R.le_b k _
    rw [hq₀, inner_add_right, inner_smul_right, inner_smul_right]
    have := mul_lt_mul_of_pos_left (hq k) (by linarith : 0 < 1 - s)
    have := mul_le_mul_of_nonneg_left ‹⟪R.a k, y⟫ ≤ R.b k› s0
    linarith
  have pos : ∀ f, inc f v → 0 < R.limW n q₀ 0 f := by
    intro f hf
    obtain ⟨w', hw', ne⟩ := R.second hd hf
    obtain ⟨x, hx, hx'⟩ := R.facet f
    obtain ⟨t, z, t0, t1, hz, ht⟩ := cross (u2 w' ne) u1 x
    have za : ⟪R.a f, z⟫ = R.b f := by
      rcases hz with rfl | rfl
      · exact R.eq_b hf
      · exact R.eq_b hw'
    have zb : ∀ k, ⟪R.a k, z⟫ ≤ R.b k := by rcases hz with rfl | rfl <;> exact fun k => R.le_b k _
    refine R.limW_pos (R.lim_nhds (u := (1 - t) • x + t • z - q₀) hq0 (nu _ ?_) ?_ fun k hk => ?_)
    · rw [inner_sub_right, ht, hs, sub_self]
    · rw [add_sub_cancel, inner_add_right, inner_smul_right, inner_smul_right, hx, za]; ring
    · rw [add_sub_cancel, inner_add_right, inner_smul_right, inner_smul_right]
      have := mul_lt_mul_of_pos_left (hx' k hk) (by linarith : 0 < 1 - t)
      have := mul_le_mul_of_nonneg_left (zb k) t0
      linarith
  have zero : ∀ f, ¬ inc f v → R.limW n q₀ 0 f = 0 := by
    intro f hf
    refine R.limW_zero (measure_mono_null (fun x hx => ?_) (null_line hd n))
    rcases R.lim_ray (hq0 f) hx with e | ⟨r, r0, hr⟩
    · have : x = ⟪n, x⟫ • n := by rw [hor, sub_eq_zero] at e; exact e
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exfalso
      have := R.face_lt (c := u) (h := h) (fun w hw => u2 w fun e => hf (e ▸ hw)) hr
      rw [inner_add_right, inner_smul_right, hs, un' _ (inner_hor hn x)] at this
      linarith
  have ev := eventually_unique (inc := inc) (l := 𝓝[>] (0:ℝ)) (W := fun ε f => R.W n q₀ 0 ε f)
    (fun f => R.tendsto_W n q₀ 0 f) (Eventually.of_forall fun ε f => R.W_nonneg n q₀ 0 ε f)
    hcl pos zero
  obtain ⟨ε, h1, h2⟩ := (ev.and (eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0))).exists
  obtain ⟨R', hR'⟩ := R.exists_weight (q₀ := q₀) hn (H := 0) (ε := ε) h2 (fun k => by
    simpa [slack] using hq0 k)
  refine ⟨R', ?_⟩
  have : R'.weight = fun f => R.W n q₀ 0 ε f := funext hR'
  rw [this]; exact h1

end Realization

/-- In dimension d ≥ 3 the shape of the statement in the paper: if the star at v is maximal, some
realization of the type has it as its only optimal family. -/
theorem every_dimension (hd : 3 ≤ dim) {F V : Type} [Fintype F] [DecidableEq F] [Finite V] {inc : F → V → Prop}
    [∀ f v, Decidable (inc f v)] (R : Realization dim inc) (v : V) :
    (∃ R' : Realization dim inc, ∀ A, Optimal inc R'.weight A ↔ A = star inc v) ↔ Closed inc v :=
  R.part_one (by omega) v

/-- A solid in the sense of `Polytope`, seen as a polytope in dimension 3. -/
def ofSolid {F V : Type} {inc : F → V → Prop} (R : Realize.Realization inc) : Realization 3 inc :=
  ⟨R.p, R.a, R.b, R.hull, R.inside, R.facet, R.vertex, R.inc_iff⟩
/-- For `dim` = 3 the weights are those of `Polytope`. -/
theorem ofSolid_weight {F V : Type} {inc : F → V → Prop} (R : Realize.Realization inc) :
    (ofSolid R).weight = R.weight := rfl
end Realize.AnyDim
