/-
  Theorem 8.11: Theorem 8.1 (2) in every dimension. The polytope is stretched away from the affine hull
  of a simplex whose vertices are the witnesses of a smallest intersecting family without a common vertex.
-/
import EKR.AnyDimension
import EKR.Realizations
set_option linter.all false
set_option linter.deprecated false

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace Realize.AnyDim
variable {dim : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin dim)
variable {F V : Type} {inc : F → V → Prop}
namespace Realization
variable (R : Realization dim inc)

/-- the image under an invertible linear map T with inverse S -/
noncomputable def linear (S T : E →ₗ[ℝ] E) (h1 : ∀ x, S (T x) = x) (h2 : ∀ x, T (S x) = x) :
    Realization dim inc where
  p v := T (R.p v)
  a f := LinearMap.adjoint S (R.a f)
  b := R.b
  hull := by
    have e : range (fun v => T (R.p v)) = T '' range R.p := by rw [← range_comp]; rfl
    rw [e, ← T.image_convexHull, R.hull]
    ext x
    simp only [mem_image, mem_setOf_eq, LinearMap.adjoint_inner_left]
    constructor
    · rintro ⟨y, hy, rfl⟩ f; rw [h1]; exact hy f
    · intro hx; exact ⟨S x, hx, h2 x⟩
  inside := by
    obtain ⟨x, hx⟩ := R.inside
    exact ⟨T x, fun f => by rw [LinearMap.adjoint_inner_left, h1]; exact hx f⟩
  facet f := by
    obtain ⟨x, hx, k⟩ := R.facet f
    exact ⟨T x, by rw [LinearMap.adjoint_inner_left, h1]; exact hx,
      fun g hg => by rw [LinearMap.adjoint_inner_left, h1]; exact k g hg⟩
  vertex v := by
    obtain ⟨u, k, h3, h4⟩ := R.vertex v
    exact ⟨LinearMap.adjoint S u, k, by rw [LinearMap.adjoint_inner_left, h1]; exact h3,
      fun w hw => by rw [LinearMap.adjoint_inner_left, h1]; exact h4 w hw⟩
  inc_iff f v := by rw [LinearMap.adjoint_inner_left, h1]; exact R.inc_iff f v

theorem linear_cone (S T : E →ₗ[ℝ] E) (h1 : ∀ x, S (T x) = x) (h2 : ∀ x, T (S x) = x) (q : E) (f : F) :
    (R.linear S T h1 h2).cone (T q) f = {u | S u ∈ R.cone q f} := by
  ext u
  simp only [cone, mem_setOf_eq, mem_face, linear, LinearMap.adjoint_inner_left, map_add, map_smul, h1]

/-- the share of the directions u for which S u sees f from q -/
noncomputable def share (S : E →ₗ[ℝ] E) (q : E) (f : F) : ℝ :=
  volume.real (Metric.ball (0:E) 1 ∩ {u | S u ∈ R.cone q f}) / volume.real (Metric.ball (0:E) 1)

theorem exists_share [Finite F] [Finite V] (S T : E →ₗ[ℝ] E) (h1 : ∀ x, S (T x) = x) (h2 : ∀ x, T (S x) = x)
    {q : E} (hq : ∀ f, ⟪R.a f, q⟫ < R.b f) : ∃ R' : Realization dim inc, ∀ f, R'.weight f = R.share S q f := by
  obtain ⟨R', hR'⟩ := (R.linear S T h1 h2).recentre (q := T q) (fun f => by
    change ⟪LinearMap.adjoint S (R.a f), T q⟫ < R.b f
    rw [LinearMap.adjoint_inner_left, h1]; exact hq f)
  exact ⟨R', fun f => by rw [hR', solid, linear_cone, share]⟩

theorem share_nonneg (S : E →ₗ[ℝ] E) (q : E) (f : F) : 0 ≤ R.share S q f := by unfold share; positivity

theorem cone_measurable [Finite F] {q : E} (hq : ∀ f, ⟪R.a f, q⟫ < R.b f) (S : E →ₗ[ℝ] E) (f : F) :
    MeasurableSet {u | S u ∈ R.cone q f} := by
  have c : ∀ k, Continuous fun u => ⟪R.a k, S u⟫ := fun k => by
    have := S.continuous_of_finiteDimensional; fun_prop
  have : {u | S u ∈ R.cone q f} = {u | 0 < ⟪R.a f, S u⟫} ∩ ⋂ k, {u |
      ⟪R.a k, S u⟫ * (R.b f - ⟪R.a f, q⟫) ≤ ⟪R.a f, S u⟫ * (R.b k - ⟪R.a k, q⟫)} := by
    ext u; simp only [mem_setOf_eq, R.cone_iff hq, mem_inter_iff, mem_iInter]
  rw [this]
  exact (isOpen_lt continuous_const (c f)).measurableSet.inter
    (isClosed_iInter fun k => isClosed_le ((c k).mul continuous_const) ((c f).mul continuous_const)).measurableSet
end Realization

/-- If the family K is intersecting, the weight outside K tends to zero and each member of J ⊆ K keeps a
positive weight, then in the end every optimal family contains J. -/
theorem eventually_contains' [Fintype F] [DecidableEq F] {l : Filter ℝ} {W : ℝ → F → ℝ}
    (h0 : ∀ ε f, 0 ≤ W ε f) {J K : Finset F} (hK : Intersecting inc K)
    (hz : ∀ f, f ∉ K → Tendsto (fun ε => W ε f) l (𝓝 0)) (hp : ∀ f ∈ J, ∃ μ > 0, ∀ᶠ ε in l, μ ≤ W ε f) :
    ∀ᶠ ε in l, ∀ A, Optimal inc (W ε) A → J ⊆ A := by
  have h1 : ∀ᶠ ε in l, ∀ g ∈ J, ∑ f ∈ Finset.univ \ K, W ε f < W ε g := by
    rw [Filter.eventually_all_finset]
    intro g hg
    obtain ⟨μ, μ0, hμ⟩ := hp g hg
    have T : Tendsto (fun ε => ∑ f ∈ Finset.univ \ K, W ε f) l (𝓝 0) := by
      have := tendsto_finset_sum (Finset.univ \ K) (f := fun f ε => W ε f) (a := fun _ => (0:ℝ)) (x := l)
        fun f hf => hz f (by simpa using hf)
      simpa using this
    filter_upwards [T.eventually_lt_const μ0, hμ] with ε a b using a.trans_le b
  filter_upwards [h1] with i h1 A hA g hg
  by_contra c
  have a1 := hA.2 K hK
  have a2 : wt (W i) A ≤ wt (W i) (Finset.univ.erase g) :=
    wt_mono (h0 i) fun f hf => Finset.mem_erase.2 ⟨fun e => c (e ▸ hf), Finset.mem_univ f⟩
  have a3 : wt (W i) (Finset.univ.erase g) + W i g = ∑ f, W i f := Finset.sum_erase_add _ _ (Finset.mem_univ g)
  have a4 : ∑ f ∈ Finset.univ \ K, W i f + wt (W i) K = ∑ f, W i f := Finset.sum_sdiff (Finset.subset_univ K)
  have := h1 g hg
  linarith

/-- the zero set of a nonzero linear function has measure zero -/
theorem null_ker {φ : E →ₗ[ℝ] ℝ} (h : φ ≠ 0) : volume {u : E | φ u = 0} = 0 := by
  have := Measure.addHaar_submodule (volume : Measure E) (LinearMap.ker φ) (by rwa [Ne, LinearMap.ker_eq_top])
  exact this

namespace Realization
variable (R : Realization dim inc) [Fintype F] [DecidableEq F] [Finite V]

set_option maxHeartbeats 4000000 in
include R in
/-- The construction: K is a family of at least three facets, `x f` lies on every member of K but f. -/
theorem no_star_of_witnesses {K : Finset F} (c3 : 3 ≤ K.card) {x : F → V}
    (h1 : ∀ Y ∈ K, ∀ Z ∈ K, Z ≠ Y → inc Z (x Y)) (h2 : ∀ Y ∈ K, ¬ inc Y (x Y)) :
    ∃ R' : Realization dim inc, ∀ A, Optimal inc R'.weight A → K ⊆ A := by
  classical
  set s : F → V → ℝ := fun k v => R.b k - ⟪R.a k, R.p v⟫ with hs
  have s0 : ∀ k v, 0 ≤ s k v := fun k v => sub_nonneg.2 (R.le_b k v)
  have spos : ∀ {k v}, ¬ inc k v → 0 < s k v := fun h => sub_pos.2 (R.lt_b h)
  have szero : ∀ {k v}, inc k v → s k v = 0 := fun h => sub_eq_zero.2 (R.eq_b h).symm
  have sY : ∀ Y ∈ K, 0 < s Y (x Y) := fun Y hY => spos (h2 Y hY)
  have m0 : (0:ℝ) < K.card := by exact_mod_cast (by omega : 0 < K.card)
  have m1 : (0:ℝ) < K.card - 1 := by
    have : (3:ℝ) ≤ K.card := by exact_mod_cast c3
    linarith
  have alg1 : ∀ a b c m : ℝ, b ≠ 0 → m ≠ 0 → a / b * c = m⁻¹ * ((m⁻¹ * b)⁻¹ * a * c) := by
    intro a b c m hb hm; field_simp
  have alg2 : ∀ a b c m : ℝ, b ≠ 0 → m ≠ 0 → a / b * c * (m⁻¹ * b) = a * (m⁻¹ * c) := by
    intro a b c m hb hm; field_simp
  have alg3 : ∀ A c m : ℝ, m - 1 ≠ 0 → A - (m - 1)⁻¹ * (c - A) = (m - 1)⁻¹ * (m * A - c) := by
    intro A c m hm; field_simp; ring
  -- the centre of the simplex
  set q₀ : E := (K.card:ℝ)⁻¹ • ∑ Z ∈ K, R.p (x Z) with hq₀
  have sq : ∀ k, R.b k - ⟪R.a k, q₀⟫ = (K.card:ℝ)⁻¹ * ∑ Z ∈ K, s k (x Z) := by
    intro k
    rw [hq₀, inner_smul_right, inner_sum, hs]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    field_simp
  have sqY : ∀ Y ∈ K, R.b Y - ⟪R.a Y, q₀⟫ = (K.card:ℝ)⁻¹ * s Y (x Y) := by
    intro Y hY
    rw [sq, Finset.sum_eq_single_of_mem Y hY fun Z hZ ne => szero (h1 Z hZ Y hY ne.symm)]
  have sqY0 : ∀ Y ∈ K, 0 < R.b Y - ⟪R.a Y, q₀⟫ := fun Y hY => by
    rw [sqY Y hY]; exact mul_pos (inv_pos.2 m0) (sY Y hY)
  have sq0 : ∀ k, 0 ≤ R.b k - ⟪R.a k, q₀⟫ := fun k => by
    rw [sq]; exact mul_nonneg (inv_pos.2 m0).le (Finset.sum_nonneg fun Z _ => s0 _ _)
  -- directions of the simplex
  set L : Submodule ℝ E := Submodule.span ℝ {d | ∃ Y ∈ K, ∃ Z ∈ K, d = R.p (x Y) - R.p (x Z)} with hL
  have key : ∀ v ∈ L, ∀ k, ⟪R.a k, v⟫ = ∑ Z ∈ K, ⟪R.a Z, v⟫ / s Z (x Z) * s k (x Z) := by
    intro v hv k
    induction hv using Submodule.span_induction with
    | mem d hd =>
      obtain ⟨Y, hY, W, hW, rfl⟩ := hd
      have e : ∀ Z ∈ K, ⟪R.a Z, R.p (x Y) - R.p (x W)⟫ / s Z (x Z) * s k (x Z) =
          (if Z = W then s k (x W) else 0) - (if Z = Y then s k (x Y) else 0) := by
        intro Z hZ
        have n := (sY Z hZ).ne'
        have e1 : ⟪R.a Z, R.p (x Y) - R.p (x W)⟫ = s Z (x W) - s Z (x Y) := by
          rw [inner_sub_right, hs]; ring
        have e2 : ∀ U ∈ K, s Z (x U) / s Z (x Z) * s k (x Z) = if Z = U then s k (x U) else 0 := by
          intro U hU
          split_ifs with c
          · subst c; rw [div_self n, one_mul]
          · rw [szero (h1 U hU Z hZ c), zero_div, zero_mul]
        rw [e1, sub_div, sub_mul, e2 W hW, e2 Y hY]
      rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_ite_eq' K W, Finset.sum_ite_eq' K Y,
        if_pos hW, if_pos hY, inner_sub_right, hs]
      ring
    | zero => simp
    | add u v _ _ hu hv =>
      rw [inner_add_right, hu, hv, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun Z _ => ?_
      rw [inner_add_right]; ring
    | smul t u _ hu =>
      rw [inner_smul_right, hu, Finset.mul_sum]
      refine Finset.sum_congr rfl fun Z _ => ?_
      rw [inner_smul_right]; ring
  -- a projection onto these directions
  obtain ⟨g, hg⟩ := L.subtype.exists_leftInverse_of_injective L.ker_subtype
  set P : E →ₗ[ℝ] E := L.subtype ∘ₗ g with hP
  have P1 : ∀ u, P u ∈ L := fun u => (g u).2
  have P2 : ∀ v ∈ L, P v = v := fun v hv => by
    have := congrArg (fun φ : L →ₗ[ℝ] L => ((φ ⟨v, hv⟩ : L) : E)) hg
    simpa [hP] using this
  have P3 : ∀ u, P (u - P u) = 0 := fun u => by rw [map_sub, P2 _ (P1 u), sub_self]
  set S : ℝ → E →ₗ[ℝ] E := fun ε => P + ε • (LinearMap.id - P) with hS
  have Se : ∀ ε u, S ε u = P u + ε • (u - P u) := fun ε u => by simp [hS]
  have SS : ∀ ε δ : ℝ, ε * δ = 1 → ∀ u, S ε (S δ u) = u := by
    intro ε δ h u
    have : P (S δ u) = P u := by rw [Se, map_add, map_smul, P3, smul_zero, add_zero, P2 _ (P1 u)]
    rw [Se ε, this, Se δ, add_sub_cancel_left, smul_smul, h, one_smul, add_sub_cancel]
  -- the viewpoint
  obtain ⟨p, hp⟩ := R.inside
  set n : E := (p - q₀) - P (p - q₀) with hn
  have Pn : P n = 0 := P3 _
  -- a facet that contains the simplex
  have flat : ∀ k, R.b k - ⟪R.a k, q₀⟫ = 0 → ∀ v ∈ L, ⟪R.a k, v⟫ = 0 := by
    intro k hk v hv
    rw [sq] at hk
    have := (Finset.sum_eq_zero_iff_of_nonneg fun Z _ => s0 k (x Z)).1
      ((mul_eq_zero.1 hk).resolve_left (inv_pos.2 m0).ne')
    rw [key v hv]
    exact Finset.sum_eq_zero fun Z hZ => by rw [this Z hZ, mul_zero]
  have inside : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ k, ⟪R.a k, q₀ + ε • n⟫ < R.b k := by
    rw [eventually_all]
    intro k
    rcases (sq0 k).eq_or_lt with h | h
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have e0 : (0:ℝ) < ε := hε
      have : ⟪R.a k, n⟫ = ⟪R.a k, p⟫ - R.b k := by
        rw [hn, inner_sub_right, flat k h.symm _ (P1 _), inner_sub_right]; linarith
      rw [inner_add_right, show ⟪R.a k, ε • n⟫ = ε * ⟪R.a k, n⟫ from inner_smul_right _ _ _, this]
      nlinarith [mul_pos e0 (sub_pos.2 (hp k))]
    · have c : Continuous fun ε : ℝ => ⟪R.a k, q₀ + ε • n⟫ := by fun_prop
      have t := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      exact t.eventually_lt_const (by simpa using sub_pos.1 h)
  -- the family of all facets that miss at most one of the points
  set M : Finset F := Finset.univ.filter fun f => ∀ Y ∈ K, ∀ Z ∈ K, Y ≠ Z → inc f (x Y) ∨ inc f (x Z) with hM
  have MI : Intersecting inc M := by
    intro f hf g hg
    simp only [hM, Finset.mem_filter, Finset.mem_univ, true_and] at hf hg
    obtain ⟨A, hA, B, hB, C, hC, ab, ac, bc⟩ := Finset.two_lt_card.1 (by omega : 2 < K.card)
    have f1 := hf A hA B hB ab; have f2 := hf A hA C hC ac; have f3 := hf B hB C hC bc
    have g1 := hg A hA B hB ab; have g2 := hg A hA C hC ac; have g3 := hg B hB C hC bc
    by_contra no
    push Not at no
    have a := no (x A); have b := no (x B); have c := no (x C)
    tauto
  set W : ℝ → F → ℝ := fun ε f => R.share (S ε) (q₀ + ε • n) f with hW
  have fin : volume (Metric.ball (0:E) 1) ≠ ⊤ := measure_ball_lt_top.ne
  -- the inner products and slacks along the family
  have cA : ∀ k, Continuous fun z : E × ℝ => ⟪R.a k, S z.2 z.1⟫ := by
    intro k
    have : Continuous P := P.continuous_of_finiteDimensional
    simp only [Se]; fun_prop
  have cB : ∀ k, Continuous fun z : E × ℝ => R.b k - ⟪R.a k, q₀ + z.2 • n⟫ := by intro k; fun_prop
  -- the other facets lose their weight
  have zero : ∀ f, f ∉ M → Tendsto (fun ε => W ε f) (𝓝[>] 0) (𝓝 0) := by
    intro f hf
    simp only [hM, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    push Not at hf
    obtain ⟨Y₁, hY₁, Y₂, hY₂, ne, f1, f2⟩ := hf
    have sf : 0 < R.b f - ⟪R.a f, q₀⟫ := by
      rw [sq]
      exact mul_pos (inv_pos.2 m0) (Finset.sum_pos' (fun Z _ => s0 _ _) ⟨Y₁, hY₁, spos f1⟩)
    -- outside a null set the functions have different values
    set τ : F → E →ₗ[ℝ] ℝ := fun Z => (R.b Z - ⟪R.a Z, q₀⟫)⁻¹ • ((innerₛₗ ℝ (R.a Z)) ∘ₗ P) with hτ
    have τe : ∀ Z u, τ Z u = (R.b Z - ⟪R.a Z, q₀⟫)⁻¹ * ⟪R.a Z, P u⟫ := fun Z u => by simp [hτ]
    have nul : volume {u : E | τ Y₁ u = τ Y₂ u} = 0 := by
      have : {u : E | τ Y₁ u = τ Y₂ u} = {u | (τ Y₁ - τ Y₂) u = 0} := by
        ext u; simp [sub_eq_zero]
      rw [this]
      refine null_ker fun h => ?_
      have h := congrArg (fun φ : E →ₗ[ℝ] ℝ => φ (R.p (x Y₁) - R.p (x Y₂))) h
      simp only [LinearMap.sub_apply, LinearMap.zero_apply, τe] at h
      rw [P2 _ (Submodule.subset_span ⟨Y₁, hY₁, Y₂, hY₂, rfl⟩), inner_sub_right, inner_sub_right,
        R.eq_b (h1 Y₂ hY₂ Y₁ hY₁ ne), R.eq_b (h1 Y₁ hY₁ Y₂ hY₂ ne.symm)] at h
      have a1 := mul_pos (inv_pos.2 (sqY0 Y₁ hY₁)) (sY Y₁ hY₁)
      have a2 := mul_pos (inv_pos.2 (sqY0 Y₂ hY₂)) (sY Y₂ hY₂)
      simp only [hs] at a1 a2
      nlinarith
    -- there the facet is not seen in the end
    have gone : ∀ u : E, τ Y₁ u ≠ τ Y₂ u → ∀ᶠ ε in 𝓝[>] (0:ℝ), S ε u ∉ R.cone (q₀ + ε • n) f := by
      intro u hu
      obtain ⟨Y, hY, hmax⟩ := K.exists_max_image (fun Z => τ Z u) ⟨Y₁, hY₁⟩
      have avg : ⟪R.a f, P u⟫ = (K.card:ℝ)⁻¹ * ∑ Z ∈ K, τ Z u * s f (x Z) := by
        rw [key _ (P1 u), Finset.mul_sum]
        refine Finset.sum_congr rfl fun Z hZ => ?_
        rw [τe, sqY Z hZ]
        exact alg1 _ _ _ _ (sY Z hZ).ne' m0.ne'
      have lt : ⟪R.a f, P u⟫ < τ Y u * (R.b f - ⟪R.a f, q₀⟫) := by
        rw [avg, sq, mul_left_comm]
        refine mul_lt_mul_of_pos_left ?_ (inv_pos.2 m0)
        rw [Finset.mul_sum]
        refine Finset.sum_lt_sum (fun Z hZ => mul_le_mul_of_nonneg_right (hmax Z hZ) (s0 _ _)) ?_
        rcases lt_or_gt_of_ne hu with h | h
        · exact ⟨Y₁, hY₁, mul_lt_mul_of_pos_right (h.trans_le (hmax Y₂ hY₂)) (spos f1)⟩
        · exact ⟨Y₂, hY₂, mul_lt_mul_of_pos_right (h.trans_le (hmax Y₁ hY₁)) (spos f2)⟩
      have lt2 : ⟪R.a f, P u⟫ * (R.b Y - ⟪R.a Y, q₀⟫) < ⟪R.a Y, P u⟫ * (R.b f - ⟪R.a f, q₀⟫) := by
        have p := sqY0 Y hY
        have := mul_lt_mul_of_pos_right lt p
        rw [τe] at this
        calc _ < _ := this
          _ = _ := by field_simp
      have c : ∀ k, Continuous fun ε : ℝ => ⟪R.a k, S ε u⟫ := fun k => (cA k).comp (by fun_prop : Continuous fun ε : ℝ => (u, ε))
      have c' : ∀ k, Continuous fun ε : ℝ => R.b k - ⟪R.a k, q₀ + ε • n⟫ := fun k => by fun_prop
      have ev : ∀ᶠ ε in 𝓝 (0:ℝ), ⟪R.a f, S ε u⟫ * (R.b Y - ⟪R.a Y, q₀ + ε • n⟫) <
          ⟪R.a Y, S ε u⟫ * (R.b f - ⟪R.a f, q₀ + ε • n⟫) :=
        Tendsto.eventually_lt (((c f).mul (c' Y)).tendsto 0) (((c Y).mul (c' f)).tendsto 0) (by simpa [Se] using lt2)
      filter_upwards [nhdsWithin_le_nhds ev, inside] with ε h1 h2 h3
      exact absurd (((R.cone_iff h2 f).1 h3).2 Y) (not_le.2 h1)
    have T : Tendsto (fun ε => volume (Metric.ball (0:E) 1 ∩ {u | S ε u ∈ R.cone (q₀ + ε • n) f})) (𝓝[>] 0) (𝓝 0) := by
      have mm : ∀ᶠ ε in 𝓝[>] (0:ℝ), MeasurableSet {u | S ε u ∈ R.cone (q₀ + ε • n) f} := by
        filter_upwards [inside] with ε h using R.cone_measurable h _ _
      have := tendsto_lintegral_filter_of_dominated_convergence (μ := volume.restrict (Metric.ball (0:E) 1))
        (l := 𝓝[>] (0:ℝ)) (F := fun ε => {u | S ε u ∈ R.cone (q₀ + ε • n) f}.indicator fun _ => (1:ENNReal))
        (f := fun _ => 0) (fun _ => 1)
        (by filter_upwards [mm] with ε h using measurable_const.indicator h)
        (Eventually.of_forall fun ε => Eventually.of_forall fun u => indicator_le_self' (fun _ _ => zero_le) u)
        (by simpa using fin)
        (by
          refine ae_restrict_of_ae ?_
          have : ∀ᵐ u ∂(volume : Measure E), ¬ τ Y₁ u = τ Y₂ u := by rw [ae_iff]; simpa using nul
          filter_upwards [this] with u hu
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [gone u hu] with ε h
          exact (indicator_of_notMem (s := {u | S ε u ∈ R.cone (q₀ + ε • n) f}) h _).symm)
      rw [lintegral_zero] at this
      refine this.congr' ?_
      filter_upwards [mm] with ε h
      rw [lintegral_indicator h, setLIntegral_one, Measure.restrict_apply h, inter_comm]
    have T2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp T
    have := T2.div_const (volume.real (Metric.ball (0:E) 1))
    simpa [hW, share, Function.comp_def, measureReal_def] using this
  -- the members of K keep a positive weight
  have pos : ∀ Y ∈ K, ∃ μ > 0, ∀ᶠ ε in 𝓝[>] (0:ℝ), μ ≤ W ε Y := by
    intro Y hY
    -- the centre of the opposite side
    set v : E := (K.card - 1 : ℝ)⁻¹ • (q₀ - R.p (x Y)) with hv
    have vL : v ∈ L := by
      refine L.smul_mem _ ?_
      have : q₀ - R.p (x Y) = (K.card:ℝ)⁻¹ • ∑ Z ∈ K, (R.p (x Z) - R.p (x Y)) := by
        rw [hq₀, Finset.sum_sub_distrib, Finset.sum_const, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
          inv_mul_cancel₀ m0.ne', one_smul]
      rw [this]
      exact L.smul_mem _ (L.sum_mem fun Z hZ => Submodule.subset_span ⟨Z, hZ, Y, hY, rfl⟩)
    have sv : ∀ k, R.b k - ⟪R.a k, q₀⟫ - ⟪R.a k, v⟫ = (K.card - 1 : ℝ)⁻¹ * ∑ Z ∈ K.erase Y, s k (x Z) := by
      intro k
      have e1 : ⟪R.a k, v⟫ = (K.card - 1 : ℝ)⁻¹ * (s k (x Y) - (R.b k - ⟪R.a k, q₀⟫)) := by
        rw [hv, inner_smul_right, inner_sub_right, hs]; ring
      have e2 := Finset.sum_erase_add K (fun Z => s k (x Z)) hY
      have e3 := sq k
      rw [e1]
      have : ∑ Z ∈ K, s k (x Z) = K.card * (R.b k - ⟪R.a k, q₀⟫) := by rw [e3, ← mul_assoc, mul_inv_cancel₀ m0.ne', one_mul]
      have e4 : ∑ Z ∈ K.erase Y, s k (x Z) = K.card * (R.b k - ⟪R.a k, q₀⟫) - s k (x Y) := by linarith
      rw [e4]
      exact alg3 _ _ _ m1.ne'
    have Yv : ⟪R.a Y, v⟫ = R.b Y - ⟪R.a Y, q₀⟫ := by
      have := sv Y
      rw [Finset.sum_eq_zero fun Z hZ => szero (h1 Z (Finset.mem_of_mem_erase hZ) Y hY (Finset.ne_of_mem_erase hZ).symm),
        mul_zero] at this
      linarith
    -- facets that contain the opposite side
    have prop : ∀ k, (∀ Z ∈ K.erase Y, s k (x Z) = 0) → ∀ u ∈ L,
        ⟪R.a k, u⟫ * (R.b Y - ⟪R.a Y, q₀⟫) = ⟪R.a Y, u⟫ * (R.b k - ⟪R.a k, q₀⟫) := by
      intro k hk u hu
      have e1 : ⟪R.a k, u⟫ = ⟪R.a Y, u⟫ / s Y (x Y) * s k (x Y) := by
        rw [key u hu k]
        exact Finset.sum_eq_single_of_mem Y hY fun Z hZ ne => by rw [hk Z (Finset.mem_erase.2 ⟨ne, hZ⟩), mul_zero]
      have e2 : R.b k - ⟪R.a k, q₀⟫ = (K.card:ℝ)⁻¹ * s k (x Y) := by
        rw [sq, Finset.sum_eq_single_of_mem Y hY fun Z hZ ne => hk Z (Finset.mem_erase.2 ⟨ne, hZ⟩)]
      rw [e1, e2, sqY Y hY]
      exact alg2 _ _ _ _ (sY Y hY).ne' m0.ne'
    -- a point that is only on Y gives the direction
    obtain ⟨z, hz, hz'⟩ := R.facet Y
    set ζ : E := z - (q₀ + v) with hζ
    set u₀ : E := v + (ζ - P ζ - n) with hu₀
    have Pu₀ : P u₀ = v := by rw [hu₀, map_add, P2 v vL, map_sub, P3, Pn, sub_zero, add_zero]
    have near : ∀ᶠ y in 𝓝 u₀ ×ˢ 𝓝[>] (0:ℝ), 0 < ⟪R.a Y, S y.2 y.1⟫ ∧ ∀ k,
        ⟪R.a k, S y.2 y.1⟫ * (R.b Y - ⟪R.a Y, q₀ + y.2 • n⟫) ≤
          ⟪R.a Y, S y.2 y.1⟫ * (R.b k - ⟪R.a k, q₀ + y.2 • n⟫) := by
      have le : 𝓝 u₀ ×ˢ 𝓝[>] (0:ℝ) ≤ 𝓝 (u₀, (0:ℝ)) := by
        rw [nhds_prod_eq]; exact Filter.prod_mono le_rfl nhdsWithin_le_nhds
      have S0 : S 0 u₀ = v := by rw [Se, zero_smul, add_zero, Pu₀]
      refine Eventually.and ?_ ?_
      · refine le (((cA Y).tendsto (u₀, 0)).eventually_const_lt ?_)
        simp only [S0, Yv]; exact sqY0 Y hY
      rw [eventually_all]
      intro k
      by_cases hk : ∀ Z ∈ K.erase Y, s k (x Z) = 0
      · by_cases kY : k = Y
        · subst kY; exact Eventually.of_forall fun _ => le_rfl
        -- both sides agree at ε = 0; compare the next term
        have cP : Continuous P := P.continuous_of_finiteDimensional
        set D : E × ℝ → ℝ := fun y => ⟪R.a Y, y.1 - P y.1⟫ * (R.b k - ⟪R.a k, q₀⟫) - ⟪R.a Y, P y.1⟫ * ⟪R.a k, n⟫
          - ⟪R.a k, y.1 - P y.1⟫ * (R.b Y - ⟪R.a Y, q₀⟫) + ⟪R.a k, P y.1⟫ * ⟪R.a Y, n⟫
          + y.2 * (⟪R.a k, y.1 - P y.1⟫ * ⟪R.a Y, n⟫ - ⟪R.a Y, y.1 - P y.1⟫ * ⟪R.a k, n⟫) with hD
        have cD : Continuous D := by rw [hD]; fun_prop
        have D0 : 0 < D (u₀, 0) := by
          have kv : ⟪R.a k, v⟫ = R.b k - ⟪R.a k, q₀⟫ := by
            have := sv k
            rw [Finset.sum_eq_zero hk, mul_zero] at this; linarith
          have r : u₀ - v = ζ - P ζ - n := by rw [hu₀]; abel
          have kz : ⟪R.a k, ζ⟫ < 0 := by
            rw [hζ, inner_sub_right, inner_add_right, kv]; linarith [hz' k kY]
          have Yz : ⟪R.a Y, ζ⟫ = 0 := by
            rw [hζ, inner_sub_right, inner_add_right, Yv, hz]; ring
          have pr := prop k hk (P ζ) (P1 ζ)
          have g1 : ⟪R.a Y, u₀ - v⟫ = - ⟪R.a Y, P ζ⟫ - ⟪R.a Y, n⟫ := by
            rw [r, inner_sub_right, inner_sub_right, Yz]; ring
          have g2 : ⟪R.a k, u₀ - v⟫ = ⟪R.a k, ζ⟫ - ⟪R.a k, P ζ⟫ - ⟪R.a k, n⟫ := by
            rw [r, inner_sub_right, inner_sub_right]
          have g3 : D (u₀, 0) = - ⟪R.a k, ζ⟫ * (R.b Y - ⟪R.a Y, q₀⟫) := by
            change ⟪R.a Y, u₀ - P u₀⟫ * (R.b k - ⟪R.a k, q₀⟫) - ⟪R.a Y, P u₀⟫ * ⟪R.a k, n⟫
              - ⟪R.a k, u₀ - P u₀⟫ * (R.b Y - ⟪R.a Y, q₀⟫) + ⟪R.a k, P u₀⟫ * ⟪R.a Y, n⟫
              + 0 * (⟪R.a k, u₀ - P u₀⟫ * ⟪R.a Y, n⟫ - ⟪R.a Y, u₀ - P u₀⟫ * ⟪R.a k, n⟫) = _
            rw [Pu₀, g1, g2, Yv, kv]
            linear_combination pr
          rw [g3]
          exact mul_pos (neg_pos.2 kz) (sqY0 Y hY)
        have posε : ∀ᶠ y in 𝓝 u₀ ×ˢ 𝓝[>] (0:ℝ), 0 < y.2 := tendsto_snd.eventually self_mem_nhdsWithin
        filter_upwards [le ((cD.tendsto (u₀, 0)).eventually_const_lt D0), posε] with y hy hε
        have e := prop k hk (P y.1) (P1 y.1)
        have id : ⟪R.a Y, S y.2 y.1⟫ * (R.b k - ⟪R.a k, q₀ + y.2 • n⟫) -
            ⟪R.a k, S y.2 y.1⟫ * (R.b Y - ⟪R.a Y, q₀ + y.2 • n⟫) = y.2 * D y := by
          simp only [hD, Se, inner_add_right, inner_smul_right]
          linear_combination -e
        have := mul_pos hε hy
        linarith
      · push Not at hk
        obtain ⟨Z, hZ, hZ'⟩ := hk
        have st : ⟪R.a k, v⟫ < R.b k - ⟪R.a k, q₀⟫ := by
          have := mul_pos (inv_pos.2 m1) (Finset.sum_pos' (fun Z _ => s0 k (x Z)) ⟨Z, hZ, lt_of_le_of_ne (s0 _ _) (Ne.symm hZ')⟩)
          rw [← sv k] at this; linarith
        have : ∀ᶠ y in 𝓝 (u₀, (0:ℝ)), ⟪R.a k, S y.2 y.1⟫ * (R.b Y - ⟪R.a Y, q₀ + y.2 • n⟫) <
            ⟪R.a Y, S y.2 y.1⟫ * (R.b k - ⟪R.a k, q₀ + y.2 • n⟫) :=
          Tendsto.eventually_lt (((cA k).mul (cB Y)).tendsto _) (((cA Y).mul (cB k)).tendsto _) (by
            change ⟪R.a k, S 0 u₀⟫ * (R.b Y - ⟪R.a Y, q₀ + (0:ℝ) • n⟫) < ⟪R.a Y, S 0 u₀⟫ * (R.b k - ⟪R.a k, q₀ + (0:ℝ) • n⟫)
            rw [S0, Yv, zero_smul, add_zero, mul_comm]; exact mul_lt_mul_of_pos_left st (sqY0 Y hY))
        exact (this.filter_mono le).mono fun _ h => h.le
    -- a neighbourhood that is seen for all small ε
    obtain ⟨pa, ha, pb, hb, hab⟩ := Filter.eventually_prod_iff.1 near
    set t : ℝ := (‖u₀‖ + 1)⁻¹ with ht
    have t0 : 0 < t := by positivity
    set U : Set E := {u | pa (t⁻¹ • u)} with hU
    have U1 : U ∈ 𝓝 (t • u₀) := by
      have c : Continuous fun u : E => t⁻¹ • u := by fun_prop
      have := c.tendsto (t • u₀)
      rw [smul_smul, inv_mul_cancel₀ t0.ne', one_smul] at this
      exact this.eventually ha
    have U2 : Metric.ball (0:E) 1 ∈ 𝓝 (t • u₀) := Metric.isOpen_ball.mem_nhds (by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg t0.le, ht, inv_mul_lt_iff₀ (by positivity)]
      linarith)
    refine ⟨volume.real (Metric.ball (0:E) 1 ∩ U) / volume.real (Metric.ball (0:E) 1), div_pos
      (ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds _ (inter_mem U2 U1)).ne'
        (measure_ne_top_of_subset inter_subset_left fin)) ball_pos, ?_⟩
    filter_upwards [hb, inside] with ε h3 h4
    refine div_le_div_of_nonneg_right (measureReal_mono (fun u hu => ⟨hu.1, ?_⟩)
      (measure_ne_top_of_subset inter_subset_left fin)) ball_pos.le
    have := hab hu.2 h3
    simp only at this
    refine (R.cone_iff h4 Y).2 ?_
    have k1 : ∀ k, ⟪R.a k, S ε (t⁻¹ • u)⟫ = t⁻¹ * ⟪R.a k, S ε u⟫ := fun k => by rw [map_smul, inner_smul_right]
    simp only [k1] at this
    have ti := inv_pos.2 t0
    refine ⟨(mul_pos_iff_of_pos_left ti).1 this.1, fun k => ?_⟩
    have := this.2 k
    rw [mul_assoc, mul_assoc] at this
    exact le_of_mul_le_mul_left this ti
  have ev := eventually_contains' (inc := inc) (l := 𝓝[>] (0:ℝ)) (W := W) (J := K) (K := M)
    (fun ε f => R.share_nonneg _ _ _) MI zero pos
  obtain ⟨ε, ⟨e1, e2⟩, e3⟩ := ((ev.and inside).and (self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0))).exists
  have e3 : (0:ℝ) < ε := e3
  obtain ⟨R', hR'⟩ := R.exists_share (S ε) (S ε⁻¹) (SS _ _ (mul_inv_cancel₀ e3.ne')) (SS _ _ (inv_mul_cancel₀ e3.ne')) e2
  refine ⟨R', ?_⟩
  have : R'.weight = W ε := funext hR'
  rw [this]; exact e1

variable [∀ f v, Decidable (inc f v)]

include R in
/-- Theorem 8.1 (2) in every positive dimension: some realization has no optimal star exactly when some
intersecting family of facets has no common vertex. -/
theorem part_two (hd : 1 ≤ dim) :
    (∃ R' : Realization dim inc, ∀ v, ¬ Optimal inc R'.weight (star inc v)) ↔ ¬ Conformal inc := by
  constructor
  · rintro ⟨R', h⟩ c
    obtain ⟨A, hA⟩ := Realize.Realization.exists_optimal (inc := inc) R'.weight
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
  haveI ne : Nonempty V := by
    by_contra c
    haveI := not_nonempty_iff.1 c
    obtain ⟨q, hq⟩ := R.inside
    have : q ∈ R.body := R.mem_body.2 fun f => (hq f).le
    rw [body, range_eq_empty, convexHull_empty] at this
    exact this
  have wit : ∀ f ∈ K, ∃ v, ∀ g ∈ K.erase f, inc g v := by
    intro f hf
    by_contra c
    push Not at c
    have := hmin (K.erase f) ⟨fun a ha b hb => KI a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb), c⟩
    exact absurd this (not_le.2 (Finset.card_erase_lt_of_mem hf))
  choose! x hx using wit
  have miss : ∀ Y ∈ K, ¬ inc Y (x Y) := by
    intro Y hY h
    obtain ⟨g, g1, g2⟩ := KN (x Y)
    by_cases e : g = Y
    · exact g2 (e ▸ h)
    · exact g2 (hx Y hY g (Finset.mem_erase.2 ⟨e, g1⟩))
  have c3 : 3 ≤ K.card := by
    by_contra c
    have : K.card ≤ 2 := by omega
    obtain ⟨f, f1, -⟩ := KN (Classical.arbitrary V)
    by_cases h : ∃ g ∈ K, g ≠ f
    · obtain ⟨g, g1, g2⟩ := h
      obtain ⟨v, v1, v2⟩ := KI f f1 g g1
      obtain ⟨k, k1, k2⟩ := KN v
      have : ({f, g, k} : Finset F).card = 3 := Finset.card_eq_three.2
        ⟨f, g, k, g2.symm, fun e => k2 (e ▸ v1), fun e => k2 (e ▸ v2), rfl⟩
      have := Finset.card_le_card (show ({f, g, k} : Finset F) ⊆ K by
        intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl <;> assumption)
      omega
    · push Not at h
      obtain ⟨v, v1, -⟩ := KI f f1 f f1
      obtain ⟨k, k1, k2⟩ := KN v
      exact k2 (h k k1 ▸ v1)
  obtain ⟨R', hR'⟩ := R.no_star_of_witnesses c3
    (fun Y hY Z hZ ne => hx Y hY Z (Finset.mem_erase.2 ⟨ne, hZ⟩)) miss
  refine ⟨R', fun v hv => ?_⟩
  obtain ⟨f, f1, f2⟩ := KN v
  exact f2 (by simpa [star] using hR' _ hv f1)
end Realization

/-- **Theorem 8.11.** For d ≥ 3 and a combinatorial type of convex d-polytopes, some realization has no
optimal star exactly when some intersecting family of facets has no common vertex. -/
theorem every_dimension_two (hd : 3 ≤ dim) {F V : Type} [Fintype F] [DecidableEq F] [Finite V]
    {inc : F → V → Prop} [∀ f v, Decidable (inc f v)] (R : Realization dim inc) :
    (∃ R' : Realization dim inc, ∀ v, ¬ Optimal inc R'.weight (star inc v)) ↔
      ∃ A, Intersecting inc A ∧ ¬ ∃ v, ∀ f ∈ A, inc f v := by
  rw [R.part_two (by omega)]
  unfold Conformal
  push Not
  rfl
end Realize.AnyDim
