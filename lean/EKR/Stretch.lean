/-
  The stretch and the limiting weights.
-/
import EKR.Polytope
set_option linter.all false
set_option linter.deprecated false

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace Realize

/-- a unit vector perpendicular to two given vectors -/
theorem perp (a b : E) : ∃ n : E, ‖n‖ = 1 ∧ ⟪n, a⟫ = 0 ∧ ⟪n, b⟫ = 0 := by
  have h : LinearMap.ker ((innerₛₗ ℝ a).prod (innerₛₗ ℝ b)) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨x, hx, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have h1 : ⟪a, x⟫ = 0 ∧ ⟪b, x⟫ = 0 := by simpa using hx
  refine ⟨(‖x‖)⁻¹ • x, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 x0)]
  · rw [inner_smul_left, real_inner_comm, h1.1, mul_zero]
  · rw [inner_smul_left, real_inner_comm, h1.2, mul_zero]

/-- three independent vectors span the space -/
theorem span3 {e₁ e₂ e₃ : E}
    (h : ∀ α β γ : ℝ, α • e₁ + β • e₂ + γ • e₃ = 0 → α = 0 ∧ β = 0 ∧ γ = 0) (x : E) :
    ∃ α β γ : ℝ, x = α • e₁ + β • e₂ + γ • e₃ := by
  have li : LinearIndependent ℝ ![e₁, e₂, e₃] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    obtain ⟨a, b, c⟩ := h _ _ _ hg
    intro i; fin_cases i <;> assumption
  set B := basisOfLinearIndependentOfCardEqFinrank li (by simp)
  refine ⟨B.repr x 0, B.repr x 1, B.repr x 2, ?_⟩
  have := B.sum_repr x
  rw [Fin.sum_univ_three] at this
  simpa [B] using this.symm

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
variable (R : Realization inc)

/-- the solid stretched by d = 1/c in the direction n -/
noncomputable def stretch {n : E} (hn : ‖n‖ = 1) {c d : ℝ} (h : c * d = 1) : Realization inc where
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
    ∃ R' : Realization inc, ∀ f, R'.weight f = R.W n q₀ H ε f := by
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

/-- a set of directions inside a plane has measure zero -/
theorem null_plane (x y : E) : volume (Submodule.span ℝ {x, y} : Set E) = 0 := by
  refine Measure.addHaar_submodule _ _ fun h => ?_
  have h1 : Module.finrank ℝ (Submodule.span ℝ ({x, y} : Set E)) ≤ 2 := by
    classical
    have := finrank_span_finset_le_card (R := ℝ) ({x, y} : Finset E)
    rw [Finset.coe_pair] at this
    exact this.trans Finset.card_le_two
  rw [h, finrank_top] at h1
  simp at h1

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
end Realize
