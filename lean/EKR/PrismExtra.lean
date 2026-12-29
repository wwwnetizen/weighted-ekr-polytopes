/-
  Proposition 4.3 (1), the number of optimal stars, and (4), the reflection of a right prism.
-/
import EKR.PrismWeights
import EKR.FrameWeights
set_option linter.all false
set_option linter.deprecated false

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Real
namespace Realize
namespace Realization
variable {F V : Type} {inc : F → V → Prop} (R : Realization inc)

/-- a face is the hull of its vertices -/
theorem face_hull [Finite V] (f : F) : R.face f = convexHull ℝ (R.p '' {v | inc f v}) := by
  apply Subset.antisymm
  · intro x hx
    by_contra c
    have cl : IsClosed (convexHull ℝ (R.p '' {v | inc f v})) := ((toFinite _).isCompact_convexHull ℝ).isClosed
    obtain ⟨φ, h, h1, h2⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) cl c
    have e : ∀ y, ⟪(InnerProductSpace.toDual ℝ E).symm φ, y⟫ = φ y := fun y => InnerProductSpace.toDual_symm_apply
    have := R.face_lt (f := f) (c := (InnerProductSpace.toDual ℝ E).symm φ) (h := h)
      (fun w hw => by rw [e]; exact h1 _ (subset_convexHull _ _ ⟨w, hw, rfl⟩)) hx
    rw [e] at this; linarith
  · refine convexHull_min ?_ ?_
    · rintro _ ⟨v, hv, rfl⟩; exact ⟨R.p_mem v, R.eq_b hv⟩
    · intro x hx y hy a b ha hb hab
      refine ⟨R.convex hx.1 hy.1 ha hb hab, ?_⟩
      rw [inner_add_right, inner_smul_right, inner_smul_right, hx.2, hy.2, ← add_mul, hab, one_mul]

theorem shift_body (q : E) : (R.shift q).body = (fun x => -q + x) '' R.body := by
  have : range (R.shift q).p = (fun x => -q + x) '' range R.p := by
    rw [← range_comp]; congr 1; ext v; simp [shift, sub_eq_neg_add]
  rw [body, this]
  exact convexHull_vadd (𝕜 := ℝ) (-q) (range R.p)

theorem shift_centroid [Finite F] [Finite V] (q : E) : (R.shift q).centroid = R.centroid - q := by
  obtain ⟨x, hx⟩ := R.inside
  have pos : volume.real R.body ≠ 0 := by
    have : 0 < volume R.body := (Measure.measure_pos_of_mem_nhds volume (mem_interior_iff_mem_nhds.1 (R.mem_interior hx)))
    exact (ENNReal.toReal_pos this.ne' R.compact.measure_lt_top.ne).ne'
  have mp := measurePreserving_add_left (volume : Measure E) (-q)
  have em : MeasurableEmbedding fun x : E => -q + x := (MeasurableEquiv.addLeft (-q)).measurableEmbedding
  have i1 : IntegrableOn (fun x : E => x) R.body := continuousOn_id.integrableOn_compact R.compact
  have i0 : IntegrableOn (fun _ : E => -q) R.body := continuousOn_const.integrableOn_compact R.compact
  have vol : volume.real (R.shift q).body = volume.real R.body := by
    rw [shift_body, measureReal_def, measureReal_def]
    congr 1
    rw [← mp.measure_preimage_emb em, preimage_image_eq _ em.injective]
  rw [centroid, centroid, setAverage_eq, setAverage_eq, vol, shift_body, mp.setIntegral_image_emb em]
  rw [integral_add i0 i1, setIntegral_const, smul_add, inv_smul_smul₀ pos]
  abel

theorem shift_weight [Finite F] [Finite V] (q : E) (f : F) : (R.shift q).weight f = R.weight f := by
  rw [weight, weight, shift_centroid, solid, solid]
  have : (R.shift q).cone (R.centroid - q) f = R.cone R.centroid f := by
    ext u
    simp only [cone, mem_setOf_eq, mem_face, shift, inner_add_right, inner_sub_right]
    constructor <;> rintro ⟨s, s0, h1, h2⟩ <;>
      exact ⟨s, s0, fun g => by linarith [h1 g], by linarith⟩
  rw [this]
end Realization

namespace Prism
variable {n : ℕ} [NeZero n]

/-- a right prism over any convex base: the second base is the first one moved by a vector t that is
perpendicular to its plane -/
def Right (R : Realization (inc n)) : Prop :=
  ∃ t : E, (∀ i, R.p (1, i) = R.p (0, i) + t) ∧ ∀ i j, ⟪t, R.p (0, i)⟫ = ⟪t, R.p (0, j)⟫

/-- the reflection in the midplane exchanges the bases -/
theorem Right.bases {R : Realization (inc n)} (h : Right R) : R.weight (.inl 0) = R.weight (.inl 1) := by
  obtain ⟨t, h1, h2⟩ := h
  have t0 : t ≠ 0 := by
    rintro rfl
    obtain ⟨u, k, a, b⟩ := R.vertex (0, 0)
    have := b (1, 0) (by simp)
    rw [h1, add_zero] at this; linarith
  have tt : ⟪t, t⟫ ≠ 0 := by simpa using t0
  -- put the midplane through the origin
  set q := R.p (0, 0) + (1/2 : ℝ) • t with hq
  set T := R.shift q with hT
  rw [← R.shift_weight q, ← R.shift_weight q]
  set L := ((ℝ ∙ t)ᗮ).reflection with hL
  have Lx : ∀ x, L x = x - (2 * (⟪t, x⟫ / ⟪t, t⟫)) • t := by
    intro x
    rw [hL, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, real_inner_self_eq_norm_sq]
    simp only [two_smul, two_mul, add_smul, RCLike.ofReal_real_eq_id, id]; abel
  have L0 : ∀ i, L (T.p (0, i)) = T.p (1, i) := by
    intro i
    change L (R.p (0, i) - q) = R.p (1, i) - q
    rw [Lx, h1, hq, inner_sub_right, inner_add_right, inner_smul_right, h2 i 0]
    have : 2 * ((⟪t, R.p (0, 0)⟫ - (⟪t, R.p (0, 0)⟫ + 1 / 2 * ⟪t, t⟫)) / ⟪t, t⟫) = -1 := by field_simp; ring
    rw [this]; module
  have L1 : ∀ i, L (T.p (1, i)) = T.p (0, i) := fun i => by
    rw [← L0 i, hL, Submodule.reflection_reflection]
  have st : ∀ j, {v : Fin 2 × ZMod n | inc n (.inl j) v} = {v | v.1 = j} := fun j => rfl
  refine (T.symm_weight L ?_ ?_).2
  · change L '' convexHull ℝ (range T.p) = convexHull ℝ (range T.p)
    rw [← LinearIsometryEquiv.coe_toLinearEquiv, ← LinearEquiv.coe_coe, LinearMap.image_convexHull, ← range_comp]
    congr 1; ext x; constructor
    · rintro ⟨⟨j, i⟩, rfl⟩
      rcases fin2 j with rfl | rfl
      · exact ⟨(1, i), (L0 i).symm⟩
      · exact ⟨(0, i), (L1 i).symm⟩
    · rintro ⟨⟨j, i⟩, rfl⟩
      rcases fin2 j with rfl | rfl
      · exact ⟨(1, i), L1 i⟩
      · exact ⟨(0, i), L0 i⟩
  · rw [T.face_hull, T.face_hull, ← LinearIsometryEquiv.coe_toLinearEquiv, ← LinearEquiv.coe_coe, LinearMap.image_convexHull,
      ← image_comp]
    congr 1; ext x; constructor
    · rintro ⟨⟨j, i⟩, hj, rfl⟩
      obtain rfl : j = 0 := hj
      exact ⟨(1, i), rfl, (L0 i).symm⟩
    · rintro ⟨⟨j, i⟩, hj, rfl⟩
      obtain rfl : j = 1 := hj
      exact ⟨(0, i), rfl, L0 i⟩

/-- **Proposition 4.3 (4)**: in a right prism, over any convex base, the number of optimal families for
the solid-angle weights at the centroid is even. -/
theorem Right.even {R : Realization (inc n)} (h : Right R) : Even {A | Optimal (inc n) R.weight A}.ncard :=
  Prism.even R.weight_pos h.bases

/-- **Proposition 4.3 (1)**: for n ≥ 4 the optimal families are the stars {B_j, L_i, L_(i+1)} with a
heaviest base and a heaviest pair of neighbouring sides. So their number is the product of the numbers of
heaviest bases and of heaviest pairs, and the best weight is the sum of the two maxima. -/
theorem count (hn : 4 ≤ n) {w : Fin 2 ⊕ ZMod n → ℝ} (hw : ∀ f, 0 < w f) :
    {A | Optimal (inc n) w A}.ncard = {j : Fin 2 | ∀ j', w (.inl j') ≤ w (.inl j)}.ncard *
      {i : ZMod n | ∀ i', w (.inr i') + w (.inr (i' + 1)) ≤ w (.inr i) + w (.inr (i + 1))}.ncard ∧
    ∀ A, Optimal (inc n) w A → ∀ b l, IsGreatest (range fun j => w (.inl j)) b →
      IsGreatest (range fun i => w (.inr i) + w (.inr (i + 1))) l → wt w A = b + l := by
  classical
  have ne : ∀ i : ZMod n, i ≠ i + 1 := fun i e => ne_small (n := n) (by omega) (k := 1) (by omega) (by omega) (by omega)
    (by push_cast; linear_combination -e)
  have st : ∀ j i, Realize.star (inc n) (j, i + 1) = {.inl j, .inr i, .inr (i + 1)} := General.prism_star
  have ws : ∀ j i, wt w (Realize.star (inc n) (j, i + 1)) = w (.inl j) + (w (.inr i) + w (.inr (i + 1))) := by
    intro j i
    rw [st, wt, Finset.sum_insert (by simp), Finset.sum_insert (by simpa using ne i), Finset.sum_singleton]
  have opt : ∀ A, Optimal (inc n) w A → ∃ j i, A = Realize.star (inc n) (j, i + 1) := by
    intro A hA
    obtain ⟨⟨j, k⟩, hv⟩ := General.prism_optimal hn hw (A := A) hA
    exact ⟨j, k - 1, by rw [sub_add_cancel]; exact hv⟩
  have key : ∀ j i, Optimal (inc n) w (Realize.star (inc n) (j, i + 1)) ↔
      (∀ j', w (.inl j') ≤ w (.inl j)) ∧ ∀ i', w (.inr i') + w (.inr (i' + 1)) ≤ w (.inr i) + w (.inr (i + 1)) := by
    intro j i
    constructor
    · intro h
      constructor
      · intro j'; have := h.2 _ (star_intersecting (j', i + 1)); rw [ws, ws] at this; linarith
      · intro i'; have := h.2 _ (star_intersecting (j, i' + 1)); rw [ws, ws] at this; linarith
    · rintro ⟨h1, h2⟩
      refine ⟨star_intersecting _, fun B hB => ?_⟩
      obtain ⟨A, hA⟩ := General.exists_optimal (inc := inc n) (w := w)
      obtain ⟨j', i', rfl⟩ := opt A hA
      have := hA.2 B hB
      have e := ws j' i'
      have := h1 j'; have := h2 i'
      rw [ws]
      have k : wt w B ≤ wt w (Realize.star (inc n) (j', i' + 1)) := hA.2 B hB
      linarith
  constructor
  · rw [← ncard_prod]
    rw [← InjOn.ncard_image (f := fun x : Fin 2 × ZMod n => Realize.star (inc n) (x.1, x.2 + 1))]
    · congr 1; ext A; constructor
      · intro hA
        obtain ⟨j, i, rfl⟩ := opt A hA
        exact ⟨(j, i), (key j i).1 hA, rfl⟩
      · rintro ⟨⟨j, i⟩, h, rfl⟩; exact (key j i).2 h
    · rintro ⟨j, i⟩ - ⟨j', i'⟩ - e
      have e : Realize.star (inc n) (j, i + 1) = Realize.star (inc n) (j', i' + 1) := e
      rw [st, st] at e
      have a : (Sum.inl j : Fin 2 ⊕ ZMod n) ∈ ({.inl j', .inr i', .inr (i' + 1)} : Finset _) := by rw [← e]; simp
      have b : (Sum.inr i : Fin 2 ⊕ ZMod n) ∈ ({.inl j', .inr i', .inr (i' + 1)} : Finset _) := by rw [← e]; simp
      have c : (Sum.inr (i + 1) : Fin 2 ⊕ ZMod n) ∈ ({.inl j', .inr i', .inr (i' + 1)} : Finset _) := by rw [← e]; simp
      simp at a b c
      subst a
      rcases b with b | b
      · rw [b]
      · rcases c with c | c
        · exact absurd (by push_cast; linear_combination c - b : ((2 : ℤ) : ZMod n) = 0)
            (ne_small (by omega) (by omega) (by omega) (by omega))
        · rw [c]
  · intro A hA b l hb hl
    obtain ⟨j, i, rfl⟩ := opt A hA
    obtain ⟨h1, h2⟩ := (key j i).1 hA
    rw [ws]
    obtain ⟨⟨j', e1⟩, h3⟩ := hb
    obtain ⟨⟨i', e2⟩, h4⟩ := hl
    have := h1 j'; have := h2 i'; have := h3 ⟨j, rfl⟩; have := h4 ⟨i, rfl⟩
    simp only at *; linarith
end Prism
end Realize
