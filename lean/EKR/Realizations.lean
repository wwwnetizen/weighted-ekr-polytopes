/-
  Theorem 8.1.
-/
import EKR.Vertices
set_option linter.all false
set_option linter.deprecated false

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace Realize
variable {F V : Type} [Fintype F] [DecidableEq F] [Finite V] {inc : F → V → Prop}
  [∀ f v, Decidable (inc f v)]
namespace Realization
variable (R : Realization inc)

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
/-- **Theorem 8.1 (1)**: some realization has the star at v as its only optimal family exactly
when the star cannot be enlarged. -/
theorem part_one (v : V) :
    (∃ R' : Realization inc, ∀ A, Optimal inc R'.weight A ↔ A = star inc v) ↔ Closed inc v := by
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
    obtain ⟨w', hw', ne⟩ := R.second hf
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
    refine R.limW_zero (measure_mono_null (fun x hx => ?_) (null_plane n 0))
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

omit [Finite V] in
/-- The side xw of the triangle: a facet through x and w but not y keeps a positive limit. -/
theorem side_pos {n : E} (hn : ‖n‖ = 1) {x y w : V} {f : F} (fx : inc f x) (fw : inc f w)
    (fy : ¬ inc f y) (nxy : ⟪n, R.p y - R.p x⟫ = 0) (nxw : ⟪n, R.p w - R.p x⟫ = 0)
    (hxw : R.p w ≠ R.p x) {q₀ : E} (hq₀ : q₀ = (3:ℝ)⁻¹ • (R.p x + R.p y + R.p w)) :
    0 < R.limW n q₀ 1 f := by
  set r : E := (2:ℝ)⁻¹ • (R.p x + R.p w) - q₀ with hr
  set e : E := R.p w - R.p x with he
  have rr : r = (6:ℝ)⁻¹ • e - (3:ℝ)⁻¹ • (R.p y - R.p x) := by rw [hr, hq₀, he]; module
  have nr : ⟪n, r⟫ = 0 := by rw [rr, inner_sub_right, inner_smul_right, inner_smul_right, nxy, nxw]; ring
  have ae : ⟪R.a f, e⟫ = 0 := by rw [he, inner_sub_right, R.eq_b fx, R.eq_b fw, sub_self]
  have Dy : ∀ k, R.b k - ⟪R.a k, q₀⟫ = (3:ℝ)⁻¹ * ((R.b k - ⟪R.a k, R.p x⟫) + (R.b k - ⟪R.a k, R.p y⟫) +
      (R.b k - ⟪R.a k, R.p w⟫)) := by
    intro k; rw [hq₀, inner_smul_right, inner_add_right, inner_add_right]; ring
  have Kr : ∀ k, ⟪R.a k, r⟫ = R.b k - ⟪R.a k, q₀⟫ - (2:ℝ)⁻¹ * ((R.b k - ⟪R.a k, R.p x⟫) +
      (R.b k - ⟪R.a k, R.p w⟫)) := by
    intro k; rw [hr, inner_sub_right, inner_smul_right, inner_add_right]; ring
  have A0 : 0 < R.b f - ⟪R.a f, q₀⟫ := by
    rw [Dy, R.eq_b fx, R.eq_b fw]; linarith [R.lt_b fy]
  have Ar : ⟪R.a f, r⟫ = R.b f - ⟪R.a f, q₀⟫ := by rw [Kr, R.eq_b fx, R.eq_b fw]; ring
  have sp := span3 (e₁ := e) (e₂ := r) (e₃ := n) (by
    intro α β γ h
    have g0 : γ = 0 := by
      have := congrArg (fun z => ⟪n, z⟫) h
      simpa only [inner_add_right, inner_smul_right, nxw, nr, mul_zero, zero_add,
        real_inner_self_eq_norm_sq, hn, one_pow, mul_one, inner_zero_right] using this
    subst g0
    have b0 : β = 0 := by
      have := congrArg (fun z => ⟪R.a f, z⟫) h
      simp only [inner_add_right, inner_smul_right, ae, Ar, mul_zero, zero_add, zero_mul, add_zero,
        inner_zero_right] at this
      exact (mul_eq_zero.1 this).resolve_right A0.ne'
    subst b0
    simp only [zero_smul, add_zero] at h
    exact ⟨(smul_eq_zero.1 h).resolve_right (sub_ne_zero.2 hxw), rfl, rfl⟩)
  -- the point that is only on f decides the side
  obtain ⟨z, hz, hz'⟩ := R.facet f
  obtain ⟨α, σ, τ, hzz⟩ := sp (z - (2:ℝ)⁻¹ • (R.p x + R.p w))
  have ev : ∀ k, ⟪R.a k, z⟫ - R.b k + (2:ℝ)⁻¹ * ((R.b k - ⟪R.a k, R.p x⟫) + (R.b k - ⟪R.a k, R.p w⟫))
      = α * ⟪R.a k, e⟫ + σ * ⟪R.a k, r⟫ + τ * ⟪R.a k, n⟫ := by
    intro k
    have := congrArg (fun z => ⟪R.a k, z⟫) hzz
    simp only [inner_add_right, inner_smul_right, inner_sub_right (R.a k) z] at this
    rw [← this]; ring
  have e1 : σ * (R.b f - ⟪R.a f, q₀⟫) + τ * ⟪R.a f, n⟫ = 0 := by
    have := ev f
    rw [hz, R.eq_b fx, R.eq_b fw, ae, Ar] at this; linarith
  have both : ∀ k, k ≠ f → inc k x → inc k w →
      0 < τ * (⟪R.a f, n⟫ * (R.b k - ⟪R.a k, q₀⟫) - (R.b f - ⟪R.a f, q₀⟫) * ⟪R.a k, n⟫) := by
    intro k hk kx kw
    have h1 := ev k
    have ke : ⟪R.a k, e⟫ = 0 := by rw [he, inner_sub_right, R.eq_b kx, R.eq_b kw, sub_self]
    have kr : ⟪R.a k, r⟫ = R.b k - ⟪R.a k, q₀⟫ := by rw [Kr, R.eq_b kx, R.eq_b kw]; ring
    rw [R.eq_b kx, R.eq_b kw, ke, kr] at h1
    have h2 : σ * (R.b k - ⟪R.a k, q₀⟫) + τ * ⟪R.a k, n⟫ < 0 := by linarith [hz' k hk]
    have h3 := mul_pos_of_neg_of_neg h2 (neg_neg_of_pos A0)
    have h4 : σ * (R.b f - ⟪R.a f, q₀⟫) = - (τ * ⟪R.a f, n⟫) := by linarith
    calc 0 < _ := h3
      _ = - (σ * (R.b f - ⟪R.a f, q₀⟫)) * (R.b k - ⟪R.a k, q₀⟫) -
          τ * ⟪R.a k, n⟫ * (R.b f - ⟪R.a f, q₀⟫) := by ring
      _ = _ := by rw [h4]; ring
  -- horizontal vectors, seen by facets through the side
  have horz : ∀ k, inc k x → inc k w → ∀ u, ⟪R.a k, hor n u⟫ * (R.b f - ⟪R.a f, q₀⟫) =
      ⟪R.a f, hor n u⟫ * (R.b k - ⟪R.a k, q₀⟫) := by
    intro k kx kw u
    obtain ⟨α', σ', τ', h⟩ := sp (hor n u)
    have t0 : τ' = 0 := by
      have := inner_hor hn u
      rw [h] at this
      simpa only [inner_add_right, inner_smul_right, nxw, nr, mul_zero, zero_add,
        real_inner_self_eq_norm_sq, hn, one_pow, mul_one] using this
    have ke : ⟪R.a k, e⟫ = 0 := by rw [he, inner_sub_right, R.eq_b kx, R.eq_b kw, sub_self]
    have kr : ⟪R.a k, r⟫ = R.b k - ⟪R.a k, q₀⟫ := by rw [Kr, R.eq_b kx, R.eq_b kw]; ring
    rw [h, t0]
    simp only [inner_add_right, inner_smul_right, ke, kr, ae, Ar]; ring
  have c : ∀ k, Continuous fun x : E => ⟪R.a k, hor n x⟫ := fun k => by
    have := hor_cont n; fun_prop
  set u₀ : E := r + (τ - 1) • n with hu₀
  have hu0 : hor n u₀ = r := by
    rw [hor, hu₀, inner_add_right, inner_smul_right, nr, real_inner_self_eq_norm_sq, hn]; module
  have nu0 : ⟪n, u₀⟫ = τ - 1 := by
    rw [hu₀, inner_add_right, inner_smul_right, nr, real_inner_self_eq_norm_sq, hn]; ring
  have key : ∀ᶠ u in 𝓝 u₀, 0 < ⟪R.a f, hor n u⟫ ∧ (∀ k, k ≠ f → ¬ (inc k x ∧ inc k w) →
      ⟪R.a k, hor n u⟫ * (R.b f - ⟪R.a f, q₀⟫) < ⟪R.a f, hor n u⟫ * (R.b k - ⟪R.a k, q₀⟫)) ∧
      (∀ k, k ≠ f → inc k x ∧ inc k w →
      0 < (⟪n, u⟫ + ⟪R.a f, hor n u⟫ / (R.b f - ⟪R.a f, q₀⟫)) *
        (⟪R.a f, n⟫ * (R.b k - ⟪R.a k, q₀⟫) - (R.b f - ⟪R.a f, q₀⟫) * ⟪R.a k, n⟫)) := by
    refine (((c f).tendsto u₀).eventually_const_lt (by rw [hu0, Ar]; exact A0)).and (Eventually.and ?_ ?_)
    · rw [eventually_all]; intro k
      by_cases h : k ≠ f ∧ ¬ (inc k x ∧ inc k w)
      · refine (Tendsto.eventually_lt (((c k).tendsto u₀).mul_const _) (((c f).tendsto u₀).mul_const _)
          ?_).mono fun x h _ _ => h
        rw [hu0, Ar, mul_comm]
        refine mul_lt_mul_of_pos_left ?_ A0
        rw [Kr]
        have h1 := R.le_b k x
        have h2 := R.le_b k w
        rcases not_and_or.1 h.2 with g | g <;> have := R.lt_b g <;> linarith
      · exact Eventually.of_forall fun u a b => absurd ⟨a, b⟩ h
    · rw [eventually_all]; intro k
      by_cases h : k ≠ f ∧ (inc k x ∧ inc k w)
      · have ct : Continuous fun u : E => (⟪n, u⟫ + ⟪R.a f, hor n u⟫ / (R.b f - ⟪R.a f, q₀⟫)) *
          (⟪R.a f, n⟫ * (R.b k - ⟪R.a k, q₀⟫) - (R.b f - ⟪R.a f, q₀⟫) * ⟪R.a k, n⟫) := by
          have := c f
          fun_prop
        refine ((ct.tendsto u₀).eventually_const_lt ?_).mono fun x h _ _ => h
        rw [hu0, Ar, div_self A0.ne', nu0, sub_add_cancel]
        exact both k h.1 h.2.1 h.2.2
      · exact Eventually.of_forall fun u a b => absurd ⟨a, b⟩ h
  refine R.limW_pos (u := u₀) ?_
  filter_upwards [key] with u ⟨g1, g2, g3⟩
  have T : ∀ k, Tendsto (fun ε => ⟪R.a k, str n ε u⟫) (𝓝[>] (0:ℝ)) (𝓝 ⟪R.a k, hor n u⟫) := by
    intro k
    have : Continuous fun ε : ℝ => ⟪R.a k, str n ε u⟫ := by unfold str; fun_prop
    have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [str_eq] using this
  have S : ∀ k, Tendsto (fun ε => R.slack n q₀ 1 k ε) (𝓝[>] (0:ℝ)) (𝓝 (R.b k - ⟪R.a k, q₀⟫)) := by
    intro k
    have : Continuous fun ε : ℝ => R.slack n q₀ 1 k ε := by unfold slack; fun_prop
    have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [slack] using this
  have all : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ k, ⟪R.a k, str n ε u⟫ * R.slack n q₀ 1 f ε ≤
      ⟪R.a f, str n ε u⟫ * R.slack n q₀ 1 k ε := by
    rw [eventually_all]; intro k
    by_cases k1 : k = f
    · subst k1; exact Eventually.of_forall fun _ => le_rfl
    by_cases k2 : inc k x ∧ inc k w
    · filter_upwards [eventually_mem_nhdsWithin] with ε (ε0 : 0 < ε)
      have h1 := horz k k2.1 k2.2 u
      have h2 := mul_pos (mul_pos ε0 A0) (g3 k k1 k2)
      rw [str_eq, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, slack, slack]
      have h3 : ε * (R.b f - ⟪R.a f, q₀⟫) * ((⟪n, u⟫ + ⟪R.a f, hor n u⟫ / (R.b f - ⟪R.a f, q₀⟫)) *
          (⟪R.a f, n⟫ * (R.b k - ⟪R.a k, q₀⟫) - (R.b f - ⟪R.a f, q₀⟫) * ⟪R.a k, n⟫)) =
          ε * (⟪n, u⟫ * (R.b f - ⟪R.a f, q₀⟫) + ⟪R.a f, hor n u⟫) *
          (⟪R.a f, n⟫ * (R.b k - ⟪R.a k, q₀⟫) - (R.b f - ⟪R.a f, q₀⟫) * ⟪R.a k, n⟫) := by
        field_simp
      rw [h3] at h2
      set D := R.b f - ⟪R.a f, q₀⟫
      set D' := R.b k - ⟪R.a k, q₀⟫
      set P := ⟪R.a f, hor n u⟫
      set Q := ⟪R.a k, hor n u⟫
      set An := ⟪R.a f, n⟫
      set Kn := ⟪R.a k, n⟫
      set z := ⟪n, u⟫
      have h4 : D * ((P + ε * z * An) * (D' - ε * 1 * Kn) - (Q + ε * z * Kn) * (D - ε * 1 * An)) =
          ε * (z * D + P) * (An * D' - D * Kn) := by
        linear_combination (-D + ε * An) * h1
      have h5 : 0 < (P + ε * z * An) * (D' - ε * 1 * Kn) - (Q + ε * z * Kn) * (D - ε * 1 * An) := by
        rw [← h4] at h2
        exact (pos_iff_pos_of_mul_pos h2).1 A0
      linarith
    · exact (((T k).mul (S f)).eventually_lt ((T f).mul (S k)) (g2 k k1 k2)).mono fun _ h => h.le
  filter_upwards [(T f).eventually_const_lt g1, all] with ε a b using ⟨a, b⟩

include R in
/-- Three facets that meet in pairs without a common vertex: in some realization every
optimal family contains all three. -/
theorem triple {A B C : F} {x y w : V} (Ax : inc A x) (Aw : inc A w) (Ay : ¬ inc A y)
    (Bx : inc B x) (By : inc B y) (Bw : ¬ inc B w) (Cy : inc C y) (Cw : inc C w) (Cx : ¬ inc C x) :
    ∃ R' : Realization inc, ∀ K, Optimal inc R'.weight K → A ∈ K ∧ B ∈ K ∧ C ∈ K := by
  obtain ⟨n', hn', n1', n2'⟩ := perp (R.p y - R.p x) (R.p w - R.p x)
  obtain ⟨p, hp⟩ := R.inside
  set q₀ : E := (3:ℝ)⁻¹ • (R.p x + R.p y + R.p w) with hq₀
  obtain ⟨n, hn, n1, n2, n3⟩ : ∃ n : E, ‖n‖ = 1 ∧ ⟪n, R.p y - R.p x⟫ = 0 ∧ ⟪n, R.p w - R.p x⟫ = 0 ∧
      0 ≤ ⟪n, p - q₀⟫ := by
    rcases le_total 0 ⟪n', p - q₀⟫ with h | h
    · exact ⟨n', hn', n1', n2', h⟩
    · exact ⟨-n', by rw [norm_neg, hn'], by rw [inner_neg_left, n1', neg_zero],
        by rw [inner_neg_left, n2', neg_zero], by rw [inner_neg_left]; linarith⟩
  have sp := span3 (e₁ := R.p y - R.p x) (e₂ := R.p w - R.p x) (e₃ := n) (by
    intro α β γ h
    have g0 : γ = 0 := by
      have := congrArg (fun z => ⟪n, z⟫) h
      simpa only [inner_add_right, inner_smul_right, n1, n2, mul_zero, zero_add,
        real_inner_self_eq_norm_sq, hn, one_pow, mul_one, inner_zero_right] using this
    subst g0
    have a0 := congrArg (fun z => ⟪R.a A, z⟫) h
    have b0 := congrArg (fun z => ⟪R.a B, z⟫) h
    simp only [inner_add_right, inner_smul_right, inner_sub_right, R.eq_b Ax, R.eq_b Aw, R.eq_b Bx,
      R.eq_b By, sub_self, mul_zero, zero_mul, add_zero, zero_add, inner_zero_right] at a0 b0
    have a1 := R.lt_b Ay
    have b1 := R.lt_b Bw
    exact ⟨(mul_eq_zero.1 a0).resolve_right (by linarith), (mul_eq_zero.1 b0).resolve_right (by linarith), rfl⟩)
  have Dy : ∀ k, R.b k - ⟪R.a k, q₀⟫ = (3:ℝ)⁻¹ * ((R.b k - ⟪R.a k, R.p x⟫) + (R.b k - ⟪R.a k, R.p y⟫) +
      (R.b k - ⟪R.a k, R.p w⟫)) := by
    intro k; rw [hq₀, inner_smul_right, inner_add_right, inner_add_right]; ring
  have D0 : ∀ k, ¬ (inc k x ∧ inc k y ∧ inc k w) → 0 < R.b k - ⟪R.a k, q₀⟫ := by
    intro k hk
    rw [Dy]
    have h1 := R.le_b k x; have h2 := R.le_b k y; have h3 := R.le_b k w
    by_cases a : inc k x
    · by_cases b : inc k y
      · have := R.lt_b fun c => hk ⟨a, b, c⟩; linarith
      · have := R.lt_b b; linarith
    · have := R.lt_b a; linarith
  -- the point q₀ + ε n is inside for small ε
  have slk : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ k, 0 < R.slack n q₀ 1 k ε := by
    rw [eventually_all]; intro k
    by_cases h : inc k x ∧ inc k y ∧ inc k w
    · have z : R.b k - ⟪R.a k, q₀⟫ = 0 := by rw [Dy, R.eq_b h.1, R.eq_b h.2.1, R.eq_b h.2.2]; ring
      obtain ⟨α, β, γ, e⟩ := sp (p - q₀)
      have e1 := congrArg (fun z => ⟪R.a k, z⟫) e
      have e2 := congrArg (fun z => ⟪n, z⟫) e
      simp only [inner_add_right, inner_smul_right, inner_sub_right (R.a k), R.eq_b h.1, R.eq_b h.2.1,
        R.eq_b h.2.2, sub_self, mul_zero, zero_add] at e1
      simp only [inner_add_right, inner_smul_right, n1, n2, mul_zero, zero_add,
        real_inner_self_eq_norm_sq, hn, one_pow, mul_one] at e2
      have g0 : 0 ≤ γ := by rw [← e2]; exact n3
      have : γ * ⟪R.a k, n⟫ < 0 := by linarith [hp k]
      have kn : ⟪R.a k, n⟫ < 0 := by
        by_contra c; push Not at c
        have := mul_nonneg g0 c; linarith
      filter_upwards [eventually_mem_nhdsWithin] with ε (ε0 : 0 < ε)
      rw [slack, z]
      have := mul_neg_of_pos_of_neg ε0 kn
      linarith
    · have : Continuous fun ε : ℝ => R.slack n q₀ 1 k ε := by unfold slack; fun_prop
      have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      exact this.eventually_const_lt (by simpa [slack] using D0 k h)
  -- facets with at most one of the three corners vanish in the limit
  set K : Finset F := Finset.univ.filter fun k =>
    (inc k x ∧ inc k w) ∨ (inc k x ∧ inc k y) ∨ (inc k y ∧ inc k w) with hK
  have zero : ∀ k, k ∉ K → R.limW n q₀ 1 k = 0 := by
    intro k hk
    simp only [hK, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_and] at hk
    obtain ⟨k1, k2, k3⟩ := hk
    have kD : ⟪R.a k, q₀⟫ < R.b k := sub_pos.1 (D0 k fun h => k2 h.1 h.2.1)
    refine R.limW_zero (measure_mono_null (t := (Submodule.span ℝ {n, R.p x - q₀} : Set E) ∪
      ((Submodule.span ℝ {n, R.p y - q₀} : Set E) ∪ (Submodule.span ℝ {n, R.p w - q₀} : Set E))) ?_
      (measure_union_null (null_plane _ _) (measure_union_null (null_plane _ _) (null_plane _ _))))
    intro u hu
    have ud : u = ⟪n, u⟫ • n + hor n u := by unfold hor; module
    have inn : ∀ (z : E) (t : ℝ), hor n u = t • z → u ∈ (Submodule.span ℝ {n, z} : Set E) := by
      intro z t h
      rw [ud, h]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    rcases R.lim_ray kD hu with h | ⟨s, s0, hs⟩
    · exact Or.inl (inn _ 0 (by rw [h, zero_smul]))
    · obtain ⟨α, β, γ, e⟩ := sp (q₀ + s • hor n u - R.p x)
      have g0 : γ = 0 := by
        have e2 := congrArg (fun z => ⟪n, z⟫) e
        have q1 : q₀ - R.p x = (3:ℝ)⁻¹ • (R.p y - R.p x) + (3:ℝ)⁻¹ • (R.p w - R.p x) := by rw [hq₀]; module
        have q2 : q₀ + s • hor n u - R.p x = (q₀ - R.p x) + s • hor n u := by abel
        rw [q2, q1] at e2
        simp only [inner_add_right, inner_smul_right, n1, n2, mul_zero, zero_add, inner_hor hn,
          real_inner_self_eq_norm_sq, hn, one_pow, mul_one] at e2
        exact e2.symm
      rw [g0, zero_smul, add_zero] at e
      obtain ⟨m1, m2⟩ := R.mem_face.1 hs
      have val : ∀ g, ⟪R.a g, q₀ + s • hor n u⟫ = (1 - α - β) * ⟪R.a g, R.p x⟫ + α * ⟪R.a g, R.p y⟫ +
          β * ⟪R.a g, R.p w⟫ := by
        intro g
        have := congrArg (fun z => ⟪R.a g, z⟫) e
        simp only [inner_add_right, inner_smul_right, inner_sub_right] at this
        rw [inner_add_right (R.a g) q₀, inner_smul_right (R.a g) (hor n u)]; linarith
      have a0 : 0 ≤ α := by
        have := m1 A
        rw [val, R.eq_b Ax, R.eq_b Aw] at this
        have h := R.lt_b Ay
        by_contra c; push Not at c
        have := mul_neg_of_neg_of_pos c (sub_pos.2 h); linarith
      have b0 : 0 ≤ β := by
        have := m1 B
        rw [val, R.eq_b Bx, R.eq_b By] at this
        have h := R.lt_b Bw
        by_contra c; push Not at c
        have := mul_neg_of_neg_of_pos c (sub_pos.2 h); linarith
      have c0 : 0 ≤ 1 - α - β := by
        have := m1 C
        rw [val, R.eq_b Cy, R.eq_b Cw] at this
        have h := R.lt_b Cx
        by_contra c; push Not at c
        have := mul_neg_of_neg_of_pos c (sub_pos.2 h); linarith
      rw [val] at m2
      have p1 := mul_nonneg c0 (sub_nonneg.2 (R.le_b k x))
      have p2 := mul_nonneg a0 (sub_nonneg.2 (R.le_b k y))
      have p3 := mul_nonneg b0 (sub_nonneg.2 (R.le_b k w))
      have z1 : ¬ inc k x → 1 - α - β = 0 := fun h =>
        (mul_eq_zero.1 (by linarith : (1 - α - β) * (R.b k - ⟪R.a k, R.p x⟫) = 0)).resolve_right
          (sub_pos.2 (R.lt_b h)).ne'
      have z2 : ¬ inc k y → α = 0 := fun h =>
        (mul_eq_zero.1 (by linarith : α * (R.b k - ⟪R.a k, R.p y⟫) = 0)).resolve_right
          (sub_pos.2 (R.lt_b h)).ne'
      have z3 : ¬ inc k w → β = 0 := fun h =>
        (mul_eq_zero.1 (by linarith : β * (R.b k - ⟪R.a k, R.p w⟫) = 0)).resolve_right
          (sub_pos.2 (R.lt_b h)).ne'
      have fin : ∀ z : E, q₀ + s • hor n u = z → hor n u = s⁻¹ • (z - q₀) := by
        rintro z rfl
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ s0.ne', one_smul]
      have e' : q₀ + s • hor n u = R.p x + (α • (R.p y - R.p x) + β • (R.p w - R.p x)) := by
        rw [← e]; abel
      by_cases kx : inc k x
      · refine Or.inl (inn _ _ (fin _ ?_))
        rw [e', z2 (k2 kx), z3 (k1 kx)]; simp
      · by_cases ky : inc k y
        · refine Or.inr (Or.inl (inn _ _ (fin _ ?_)))
          have b := z3 (k3 ky)
          have a : α = 1 := by have := z1 kx; linarith
          rw [e', a, b]; simp
        · refine Or.inr (Or.inr (inn _ _ (fin _ ?_)))
          have a := z2 ky
          have b : β = 1 := by have := z1 kx; linarith
          rw [e', a, b]; simp
  have xw : R.p w ≠ R.p x := fun h => by
    have := R.lt_b Bw; rw [h, R.eq_b Bx] at this; exact lt_irrefl _ this
  have xy : R.p y ≠ R.p x := fun h => by
    have := R.lt_b Ay; rw [h, R.eq_b Ax] at this; exact lt_irrefl _ this
  have yw : R.p w ≠ R.p y := fun h => by
    have := R.lt_b Bw; rw [h, R.eq_b By] at this; exact lt_irrefl _ this
  have pA : 0 < R.limW n q₀ 1 A := R.side_pos hn Ax Aw Ay n1 n2 xw hq₀
  have pB : 0 < R.limW n q₀ 1 B := R.side_pos hn Bx By Bw n2 n1 xy (by rw [hq₀]; module)
  have pC : 0 < R.limW n q₀ 1 C := R.side_pos hn Cy Cw Cx
    (by rw [← neg_sub, inner_neg_right, n1, neg_zero])
    (by rw [← sub_sub_sub_cancel_right _ _ (R.p x), inner_sub_right, n1, n2, sub_zero]) yw
    (by rw [hq₀]; module)
  have KI : Intersecting inc K := by
    intro f hf g hg
    simp only [hK, Finset.mem_filter, Finset.mem_univ, true_and] at hf hg
    rcases hf with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hg with ⟨c, d⟩ | ⟨c, d⟩ | ⟨c, d⟩ <;>
      first | exact ⟨_, a, c⟩ | exact ⟨_, a, d⟩ | exact ⟨_, b, c⟩ | exact ⟨_, b, d⟩
  have ev := eventually_contains (inc := inc) (l := 𝓝[>] (0:ℝ)) (W := fun ε f => R.W n q₀ 1 ε f)
    (fun f => R.tendsto_W n q₀ 1 f) (Eventually.of_forall fun ε f => R.W_nonneg n q₀ 1 ε f)
    (J := {A, B, C}) (K := K)
    (by
      intro f hf
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      simp only [hK, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hf with rfl | rfl | rfl
      · exact Or.inl ⟨Ax, Aw⟩
      · exact Or.inr (Or.inl ⟨Bx, By⟩)
      · exact Or.inr (Or.inr ⟨Cy, Cw⟩)) KI
    (by
      intro g hg
      rw [Finset.sum_eq_zero fun f hf => zero f (by simpa using hf)]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl | rfl <;> assumption)
  obtain ⟨ε, ⟨h1, h2⟩, h3⟩ := ((ev.and slk).and (eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0))).exists
  obtain ⟨R', hR'⟩ := R.exists_weight hn h3 h2
  refine ⟨R', fun L hL => ?_⟩
  have : R'.weight = fun f => R.W n q₀ 1 ε f := funext hR'
  rw [this] at hL
  have := h1 L hL
  exact ⟨this (by simp), this (by simp), this (by simp)⟩

include R in
omit [Finite V] in
/-- Four facets, each missing the vertex shared by the other three, are all the facets. -/
theorem four {f₁ f₂ f₃ f₄ : F} {x₁ x₂ x₃ x₄ : V}
    (h1 : ¬ inc f₁ x₁ ∧ inc f₁ x₂ ∧ inc f₁ x₃ ∧ inc f₁ x₄)
    (h2 : inc f₂ x₁ ∧ ¬ inc f₂ x₂ ∧ inc f₂ x₃ ∧ inc f₂ x₄)
    (h3 : inc f₃ x₁ ∧ inc f₃ x₂ ∧ ¬ inc f₃ x₃ ∧ inc f₃ x₄)
    (h4 : inc f₄ x₁ ∧ inc f₄ x₂ ∧ inc f₄ x₃ ∧ ¬ inc f₄ x₄) (g : F) :
    g = f₁ ∨ g = f₂ ∨ g = f₃ ∨ g = f₄ := by
  by_contra c
  push Not at c
  obtain ⟨c1, c2, c3, c4⟩ := c
  obtain ⟨z, hz, hz'⟩ := R.facet g
  have ev : ∀ (α β γ : ℝ) (y : E), y = α • (R.p x₁ - R.p x₄) + β • (R.p x₂ - R.p x₄) + γ • (R.p x₃ - R.p x₄) →
      ∀ f, ⟪R.a f, y⟫ = α * (⟪R.a f, R.p x₁⟫ - ⟪R.a f, R.p x₄⟫) + β * (⟪R.a f, R.p x₂⟫ - ⟪R.a f, R.p x₄⟫) +
        γ * (⟪R.a f, R.p x₃⟫ - ⟪R.a f, R.p x₄⟫) := by
    rintro α β γ y rfl f
    simp only [inner_add_right, inner_smul_right, inner_sub_right]
  have sp := span3 (e₁ := R.p x₁ - R.p x₄) (e₂ := R.p x₂ - R.p x₄) (e₃ := R.p x₃ - R.p x₄) (by
    intro α β γ h
    have e1 := ev α β γ 0 h.symm f₁
    have e2 := ev α β γ 0 h.symm f₂
    have e3 := ev α β γ 0 h.symm f₃
    rw [inner_zero_right, R.eq_b h1.2.1, R.eq_b h1.2.2.1, R.eq_b h1.2.2.2] at e1
    rw [inner_zero_right, R.eq_b h2.1, R.eq_b h2.2.2.1, R.eq_b h2.2.2.2] at e2
    rw [inner_zero_right, R.eq_b h3.1, R.eq_b h3.2.1, R.eq_b h3.2.2.2] at e3
    have l1 := R.lt_b h1.1; have l2 := R.lt_b h2.2.1; have l3 := R.lt_b h3.2.2.1
    exact ⟨(mul_eq_zero.1 (by linarith : α * (⟪R.a f₁, R.p x₁⟫ - R.b f₁) = 0)).resolve_right (by linarith),
      (mul_eq_zero.1 (by linarith : β * (⟪R.a f₂, R.p x₂⟫ - R.b f₂) = 0)).resolve_right (by linarith),
      (mul_eq_zero.1 (by linarith : γ * (⟪R.a f₃, R.p x₃⟫ - R.b f₃) = 0)).resolve_right (by linarith)⟩)
  obtain ⟨α, β, γ, e⟩ := sp (z - R.p x₄)
  have e1 := ev _ _ _ _ e f₁
  have e2 := ev _ _ _ _ e f₂
  have e3 := ev _ _ _ _ e f₃
  have e4 := ev _ _ _ _ e f₄
  have eg := ev _ _ _ _ e g
  rw [inner_sub_right, R.eq_b h1.2.1, R.eq_b h1.2.2.1, R.eq_b h1.2.2.2] at e1
  rw [inner_sub_right, R.eq_b h2.1, R.eq_b h2.2.2.1, R.eq_b h2.2.2.2] at e2
  rw [inner_sub_right, R.eq_b h3.1, R.eq_b h3.2.1, R.eq_b h3.2.2.2] at e3
  rw [inner_sub_right, R.eq_b h4.1, R.eq_b h4.2.1, R.eq_b h4.2.2.1] at e4
  rw [inner_sub_right, hz] at eg
  have l1 := R.lt_b h1.1; have l2 := R.lt_b h2.2.1; have l3 := R.lt_b h3.2.2.1; have l4 := R.lt_b h4.2.2.2
  have z1 := hz' f₁ (Ne.symm c1); have z2 := hz' f₂ (Ne.symm c2)
  have z3 := hz' f₃ (Ne.symm c3); have z4 := hz' f₄ (Ne.symm c4)
  have a0 : 0 < α := by
    by_contra c; push Not at c
    have := mul_nonneg_of_nonpos_of_nonpos c (by linarith : ⟪R.a f₁, R.p x₁⟫ - R.b f₁ ≤ 0); linarith
  have b0 : 0 < β := by
    by_contra c; push Not at c
    have := mul_nonneg_of_nonpos_of_nonpos c (by linarith : ⟪R.a f₂, R.p x₂⟫ - R.b f₂ ≤ 0); linarith
  have g0 : 0 < γ := by
    by_contra c; push Not at c
    have := mul_nonneg_of_nonpos_of_nonpos c (by linarith : ⟪R.a f₃, R.p x₃⟫ - R.b f₃ ≤ 0); linarith
  have d0 : 0 < 1 - α - β - γ := by
    by_contra c; push Not at c
    have := mul_nonneg_of_nonpos_of_nonpos c (by linarith : ⟪R.a f₄, R.p x₄⟫ - R.b f₄ ≤ 0); linarith
  have k1 := mul_nonneg a0.le (sub_nonneg.2 (R.le_b g x₁))
  have k2 := mul_nonneg b0.le (sub_nonneg.2 (R.le_b g x₂))
  have k3 := mul_nonneg g0.le (sub_nonneg.2 (R.le_b g x₃))
  have k4 := mul_nonneg d0.le (sub_nonneg.2 (R.le_b g x₄))
  have t1 := (mul_eq_zero.1 (by linarith : α * (R.b g - ⟪R.a g, R.p x₁⟫) = 0)).resolve_left a0.ne'
  have t2 := (mul_eq_zero.1 (by linarith : β * (R.b g - ⟪R.a g, R.p x₂⟫) = 0)).resolve_left b0.ne'
  have t3 := (mul_eq_zero.1 (by linarith : γ * (R.b g - ⟪R.a g, R.p x₃⟫) = 0)).resolve_left g0.ne'
  have t4 := (mul_eq_zero.1 (by linarith : (1 - α - β - γ) * (R.b g - ⟪R.a g, R.p x₄⟫) = 0)).resolve_left d0.ne'
  obtain ⟨q, hq⟩ := R.inside
  obtain ⟨α', β', γ', e'⟩ := sp (q - R.p x₄)
  have := ev _ _ _ _ e' g
  rw [inner_sub_right, show ⟪R.a g, R.p x₁⟫ = R.b g by linarith, show ⟪R.a g, R.p x₂⟫ = R.b g by linarith,
    show ⟪R.a g, R.p x₃⟫ = R.b g by linarith, show ⟪R.a g, R.p x₄⟫ = R.b g by linarith] at this
  have := hq g
  linarith

/-- The type is conformal: every intersecting family has a common vertex. -/
def _root_.Realize.Conformal (inc : F → V → Prop) : Prop :=
  ∀ K : Finset F, Intersecting inc K → ∃ v, ∀ f ∈ K, inc f v

omit [Finite V] [DecidableEq F] in
theorem exists_optimal (w : F → ℝ) : ∃ A, Optimal inc w A := by
  classical
  obtain ⟨B, hB, h⟩ := Finset.exists_max_image
    ((Finset.univ : Finset (Finset F)).filter fun A => Intersecting inc A) (wt w)
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun f h => absurd h (Finset.notMem_empty f)⟩⟩
  exact ⟨B, by simpa using hB, fun C hC => h C (by simpa using hC)⟩

include R in
/-- **Theorem 8.1 (2)**: some realization has no optimal star exactly when the type is
not conformal. -/
theorem part_two :
    (∃ R' : Realization inc, ∀ v, ¬ Optimal inc R'.weight (star inc v)) ↔ ¬ Conformal inc := by
  constructor
  · rintro ⟨R', h⟩ c
    obtain ⟨A, hA⟩ := exists_optimal (inc := inc) R'.weight
    obtain ⟨v, hv⟩ := c A hA.1
    refine h v ⟨star_intersecting v, fun B hB => (hA.2 B hB).trans ?_⟩
    exact wt_mono (fun f => (R'.weight_pos f).le) fun f hf => by simpa [star] using hv f hf
  intro nc
  unfold Conformal at nc
  push Not at nc
  obtain ⟨K₀, hK₀⟩ := nc
  classical
  obtain ⟨K, hK, hmin⟩ := Finset.exists_min_image
    ((Finset.univ : Finset (Finset F)).filter fun K => Intersecting inc K ∧ ∀ v, ∃ f ∈ K, ¬ inc f v)
    Finset.card ⟨K₀, by simpa using hK₀⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hK hmin
  obtain ⟨KI, KN⟩ := hK
  have wit : ∀ f ∈ K, ∃ v, ∀ g ∈ K.erase f, inc g v := by
    intro f hf
    by_contra c
    push Not at c
    have := hmin (K.erase f) ⟨fun a ha b hb => KI a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb), c⟩
    exact absurd this (not_le.2 (Finset.card_erase_lt_of_mem hf))
  have c4 : K.card ≤ 4 := minimal_le_four (fun f g h S hS => R.share_two h S hS)
    (fun ⟨v, hv⟩ => by obtain ⟨f, h1, h2⟩ := KN v; exact h2 (hv f h1)) wit
  have miss : ∀ f ∈ K, ∀ v, (∀ g ∈ K.erase f, inc g v) → ¬ inc f v := by
    intro f _ v hv h
    obtain ⟨g, g1, g2⟩ := KN v
    by_cases e : g = f
    · exact g2 (e ▸ h)
    · exact g2 (hv g (Finset.mem_erase.2 ⟨e, g1⟩))
  have hV : Nonempty V := by
    by_contra c
    rw [not_nonempty_iff] at c
    obtain ⟨q, hq⟩ := R.inside
    have := R.mem_body.2 fun f => (hq f).le
    rw [body, range_eq_empty, convexHull_empty] at this
    exact this
  have : K.card = 0 ∨ K.card = 1 ∨ K.card = 2 ∨ K.card = 3 ∨ K.card = 4 := by omega
  rcases this with h | h | h | h | h
  · obtain ⟨f, h1, -⟩ := KN hV.some
    rw [Finset.card_eq_zero.1 h] at h1; simp at h1
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h
    obtain ⟨v, hv, -⟩ := KI a (by simp) a (by simp)
    obtain ⟨f, h1, h2⟩ := KN v
    rw [Finset.mem_singleton] at h1; exact absurd (h1 ▸ hv) h2
  · obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.1 h
    obtain ⟨v, hv, hv'⟩ := KI a (by simp) b (by simp)
    obtain ⟨f, h1, h2⟩ := KN v
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with rfl | rfl <;> exact absurd ‹_› h2
  · obtain ⟨A, B, C, ab, ac, bc, rfl⟩ := Finset.card_eq_three.1 h
    obtain ⟨y, hy⟩ := wit A (by simp)
    obtain ⟨w, hw⟩ := wit B (by simp)
    obtain ⟨x, hx⟩ := wit C (by simp)
    have my := miss A (by simp) y hy
    have mw := miss B (by simp) w hw
    have mx := miss C (by simp) x hx
    obtain ⟨R', hR'⟩ := R.triple (A := A) (B := B) (C := C) (x := x) (y := y) (w := w)
      (hx A (by simp [ab, ac])) (hw A (by simp [ab, ac])) my
      (hx B (by simp [ab.symm, bc])) (hy B (by simp [ab.symm, bc])) mw
      (hy C (by simp [ac.symm, bc.symm])) (hw C (by simp [ac.symm, bc.symm])) mx
    refine ⟨R', fun v hv => ?_⟩
    obtain ⟨a, b, c⟩ := hR' _ hv
    obtain ⟨f, h1, h2⟩ := KN v
    simp only [star, Finset.mem_filter, Finset.mem_univ, true_and] at a b c
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with rfl | rfl | rfl <;> exact absurd ‹_› h2
  · -- four facets: the tetrahedron
    obtain ⟨f₁, f₂, f₃, f₄, n12, n13, n14, n23, n24, n34, rfl⟩ := Finset.card_eq_four.1 h
    obtain ⟨x₁, k1⟩ := wit f₁ (by simp)
    obtain ⟨x₂, k2⟩ := wit f₂ (by simp)
    obtain ⟨x₃, k3⟩ := wit f₃ (by simp)
    obtain ⟨x₄, k4⟩ := wit f₄ (by simp)
    have m1 := miss _ (by simp) _ k1
    have m2 := miss _ (by simp) _ k2
    have m3 := miss _ (by simp) _ k3
    have m4 := miss _ (by simp) _ k4
    have all := R.four (f₁ := f₁) (f₂ := f₂) (f₃ := f₃) (f₄ := f₄) (x₁ := x₁) (x₂ := x₂) (x₃ := x₃) (x₄ := x₄)
      ⟨m1, k2 _ (by simp [*]), k3 _ (by simp [*]), k4 _ (by simp [*])⟩
      ⟨k1 _ (by simp [*, n12.symm]), m2, k3 _ (by simp [*]), k4 _ (by simp [*])⟩
      ⟨k1 _ (by simp [*, n13.symm]), k2 _ (by simp [*, n23.symm]), m3, k4 _ (by simp [*])⟩
      ⟨k1 _ (by simp [*, n14.symm]), k2 _ (by simp [*, n24.symm]), k3 _ (by simp [*, n34.symm]), m4⟩
    refine ⟨R, fun v hv => ?_⟩
    obtain ⟨g, g1, g2⟩ := KN v
    have h1 := hv.2 _ KI
    have h2 : wt R.weight (star inc v) < wt R.weight ({f₁, f₂, f₃, f₄} : Finset F) := by
      refine Finset.sum_lt_sum_of_subset (i := g) (fun f _ => by simpa using all f) g1
        (by simpa [star] using g2) (R.weight_pos g) fun f _ _ => (R.weight_pos f).le
    linarith
end Realization
end Realize
