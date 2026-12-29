/-
  From a finite list of corners and faces to a polytope.
-/
import EKR.RegularFace
import EKR.OctahedronWeights
set_option linter.all false
set_option linter.deprecated false

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Real
namespace Realize

/-- Finite data that describe a polytope around 0: corners p, face f in the plane ⟪ν f, x⟫ = 1
with the k f + 3 corners c f 0, c f 1, ... in cyclic order. Lean proves below that this is all
that has to be checked. -/
structure Frame {F V : Type} (inc : F → V → Prop) where
  p : V → E
  ν : F → E
  k : F → ℕ
  c : ∀ f, ZMod (k f + 3) → V
  /-- the corners of f are the listed ones -/
  mem : ∀ f v, inc f v ↔ ∃ i, c f i = v
  le : ∀ f v, ⟪ν f, p v⟫ ≤ 1
  eq : ∀ f v, inc f v ↔ ⟪ν f, p v⟫ = 1
  /-- every side of f lies on another face that has no further corner of f -/
  nb : ∀ f, ZMod (k f + 3) → F
  nb₁ : ∀ f i, inc (nb f i) (c f i) ∧ inc (nb f i) (c f (i + 1))
  nb₂ : ∀ f i j, inc (nb f i) (c f j) → j = i ∨ j = i + 1
  /-- no face contains all corners of another one -/
  face : ∀ f g, g ≠ f → ∃ v, inc f v ∧ ¬ inc g v
  /-- no two corners lie on the same faces -/
  vert : ∀ v w, w ≠ v → ∃ f, inc f v ∧ ¬ inc f w

namespace Frame
variable {F V : Type} {inc : F → V → Prop} (D : Frame inc)

/-- the i-th corner of f, and the centre of f -/
def q (f : F) (i : ZMod (D.k f + 3)) : E := D.p (D.c f i)
noncomputable def o (f : F) : E := ∑ i, ((D.k f + 3 : ℕ) : ℝ)⁻¹ • D.q f i

theorem N0 (f : F) : (0:ℝ) < ((D.k f + 3 : ℕ) : ℝ) := by positivity

theorem small (f : F) {m : ℤ} (h1 : -2 ≤ m) (h2 : m ≤ 2) (h0 : m ≠ 0) : (m : ZMod (D.k f + 3)) ≠ 0 :=
  Prism.ne_small (n := D.k f + 3) (by omega) h1 h2 h0

theorem ν_q (f : F) (i) : ⟪D.ν f, D.q f i⟫ = 1 := (D.eq f _).1 ((D.mem f _).2 ⟨i, rfl⟩)

theorem ν_o (f : F) : ⟪D.ν f, D.o f⟫ = 1 := by
  rw [o, inner_sum]
  simp only [inner_smul_right, D.ν_q, mul_one]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_inv_cancel₀ (D.N0 f).ne']

/-- the plane through 0 and the side i of f, positive on the side of f -/
noncomputable def l (f : F) (i : ZMod (D.k f + 3)) : E := D.ν f - D.ν (D.nb f i)

theorem l_nonneg (f i j) : 0 ≤ ⟪D.l f i, D.q f j⟫ := by
  rw [l, inner_sub_left, D.ν_q]
  have : ⟪D.ν (D.nb f i), D.q f j⟫ ≤ 1 := D.le (D.nb f i) (D.c f j)
  linarith
theorem l_zero (f i) : ⟪D.l f i, D.q f i⟫ = 0 ∧ ⟪D.l f i, D.q f (i + 1)⟫ = 0 := by
  rw [l, inner_sub_left, inner_sub_left, D.ν_q, D.ν_q]
  have a := (D.eq _ _).1 (D.nb₁ f i).1
  have b := (D.eq _ _).1 (D.nb₁ f i).2
  exact ⟨by rw [q, a]; ring, by rw [q, b]; ring⟩
theorem l_pos (f i j) (h : ¬ (j = i ∨ j = i + 1)) : 0 < ⟪D.l f i, D.q f j⟫ := by
  refine lt_of_le_of_ne (D.l_nonneg f i j) fun e => h (D.nb₂ f i j ((D.eq _ _).2 ?_))
  rw [l, inner_sub_left, D.ν_q] at e
  change ⟪D.ν (D.nb f i), D.q f j⟫ = 1; linarith

theorem ne1 (f) (i : ZMod (D.k f + 3)) : ¬ (i = i + 1 ∨ i = i + 1 + 1) := by
  rintro (h | h)
  · exact D.small f (m := 1) (by omega) (by omega) (by omega) (by push_cast; linear_combination -h)
  · exact D.small f (m := 2) (by omega) (by omega) (by omega) (by push_cast; linear_combination -h)
theorem ne2 (f) (i : ZMod (D.k f + 3)) : ¬ (i + 1 = i - 1 ∨ i + 1 = i - 1 + 1) := by
  rintro (h | h)
  · exact D.small f (m := 2) (by omega) (by omega) (by omega) (by push_cast; linear_combination h)
  · exact D.small f (m := 1) (by omega) (by omega) (by omega) (by push_cast; linear_combination h)

theorem l_o (f i) : 0 < ⟪D.l f i, D.o f⟫ := by
  rw [o, inner_sum]
  refine Finset.sum_pos' (fun j _ => by rw [inner_smul_right]; exact mul_nonneg (by positivity) (D.l_nonneg f i j))
    ⟨i - 1, Finset.mem_univ _, ?_⟩
  rw [inner_smul_right]
  refine mul_pos (inv_pos.2 (D.N0 f)) (D.l_pos f i _ ?_)
  rintro (h | h)
  · exact D.small f (m := 1) (by omega) (by omega) (by omega) (by push_cast; linear_combination -h)
  · exact D.small f (m := 2) (by omega) (by omega) (by omega) (by push_cast; linear_combination -h)

/-- the same plane, scaled to be 1 at the centre of f -/
noncomputable def e (f : F) (i : ZMod (D.k f + 3)) : E := (⟪D.l f i, D.o f⟫)⁻¹ • D.l f i
theorem e_inn (f i x) : ⟪D.e f i, x⟫ = (⟪D.l f i, D.o f⟫)⁻¹ * ⟪D.l f i, x⟫ := by
  rw [e, inner_smul_left]; rfl
theorem e_o (f i) : ⟪D.e f i, D.o f⟫ = 1 := by rw [e_inn, inv_mul_cancel₀ (D.l_o f i).ne']
theorem e_zero (f i) : ⟪D.e f i, D.q f i⟫ = 0 ∧ ⟪D.e f i, D.q f (i + 1)⟫ = 0 := by
  rw [e_inn, e_inn, (D.l_zero f i).1, (D.l_zero f i).2]; simp
theorem e_pos (f i j) (h : ¬ (j = i ∨ j = i + 1)) : 0 < ⟪D.e f i, D.q f j⟫ := by
  rw [e_inn]; exact mul_pos (inv_pos.2 (D.l_o f i)) (D.l_pos f i j h)
theorem e_nonneg (f i j) : 0 ≤ ⟪D.e f i, D.q f j⟫ := by
  rw [e_inn]; exact mul_nonneg (inv_pos.2 (D.l_o f i)).le (D.l_nonneg f i j)

/-- a point x over f, nearest to side i, lies between the centre and that side -/
theorem sector (f : F) (i) {x : E} (h0 : 0 ≤ ⟪D.l f i, x⟫) (h : ∀ j, ⟪D.e f i, x⟫ ≤ ⟪D.e f j, x⟫) :
    ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ x = α • D.o f + β • D.q f i + γ • D.q f (i + 1) := by
  have z := D.e_zero f i
  have z1 := D.e_zero f (i + 1)
  have z2 := D.e_zero f (i - 1)
  rw [sub_add_cancel] at z2
  have q1 : 0 < ⟪D.e f (i + 1) - D.e f i, D.q f i⟫ := by
    rw [inner_sub_left, z.1, sub_zero]; exact D.e_pos f _ _ (D.ne1 f i)
  have q3 : 0 < ⟪D.e f (i - 1) - D.e f i, D.q f (i + 1)⟫ := by
    rw [inner_sub_left, z.2, sub_zero]; exact D.e_pos f _ _ (D.ne2 f i)
  have q2 : 0 < ⟪D.e f i, D.o f⟫ := by rw [e_o]; norm_num
  obtain ⟨β, α, γ, e, e1, e2, e3⟩ := lp (A := D.q f i) (B := D.o f) (D := D.q f (i + 1))
    q1 (by rw [inner_sub_left, e_o, e_o, sub_self]) (by rw [inner_sub_left, z.2, z1.1, sub_self])
    q2 z.1 z.2 q3 (by rw [inner_sub_left, z.1, z2.2, sub_self]) (by rw [inner_sub_left, e_o, e_o, sub_self]) x
  refine ⟨α, β, γ, coef ?_ q2, coef ?_ q1, coef ?_ q3, by rw [e]; abel⟩
  · rw [← e2, e_inn]; exact mul_nonneg (inv_pos.2 (D.l_o f i)).le h0
  · rw [← e1, inner_sub_left]; linarith [h (i + 1)]
  · rw [← e3, inner_sub_left]; linarith [h (i - 1)]

theorem fan (f : F) {x : E} (h : ∀ g, ⟪D.ν g, x⟫ ≤ ⟪D.ν f, x⟫) :
    ∃ i, ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ x = α • D.o f + β • D.q f i + γ • D.q f (i + 1) := by
  obtain ⟨i, hi⟩ := Finite.exists_min fun i => ⟪D.e f i, x⟫
  exact ⟨i, D.sector f i (by rw [l, inner_sub_left]; linarith [h (D.nb f i)]) hi⟩

variable [Fintype F]

theorem p_hull (v) : D.p v ∈ convexHull ℝ (range D.p) := subset_convexHull _ _ ⟨v, rfl⟩
theorem o_hull (f) : D.o f ∈ convexHull ℝ (range D.p) :=
  (convex_convexHull _ _).sum_mem (fun _ _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_inv_cancel₀ (D.N0 f).ne'])
    fun i _ => D.p_hull _

variable [Nonempty F] [Finite V]

/-- **The data describe a polytope** whose faces are exactly the listed ones. -/
noncomputable def real (z0 : (0:E) ∈ convexHull ℝ (range D.p)) : Realization inc where
  p := D.p
  a := D.ν
  b _ := 1
  hull := by
    apply Subset.antisymm
    · refine convexHull_min ?_ ?_
      · rintro _ ⟨v, rfl⟩ f; exact D.le f v
      · rw [setOf_forall]
        exact convex_iInter fun f => convex_halfSpace_le (innerₛₗ ℝ _).isLinear _
    · intro x hx
      obtain ⟨f, hf⟩ := Finite.exists_max fun f => ⟪D.ν f, x⟫
      obtain ⟨i, α, β, γ, a, b, c, e⟩ := D.fan f hf
      have t : α + β + γ ≤ 1 := by
        have := hx f
        rw [e] at this
        simp only [inner_add_right, inner_smul_right, D.ν_q, D.ν_o] at this; linarith
      rw [e]
      exact in_hull (convex_convexHull _ _) z0 (D.o_hull f) (D.p_hull _) (D.p_hull _) a b c t
  inside := ⟨0, fun f => by simp⟩
  facet f := by
    refine ⟨D.o f, D.ν_o f, fun g hg => ?_⟩
    obtain ⟨v, v1, v2⟩ := D.face f g hg
    obtain ⟨i, rfl⟩ := (D.mem f v).1 v1
    rw [o, inner_sum]
    have : ∑ i : ZMod (D.k f + 3), ((D.k f + 3 : ℕ) : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_inv_cancel₀ (D.N0 f).ne']
    rw [← this]
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
    · rw [inner_smul_right]; exact mul_le_of_le_one_right (by positivity) (D.le g _)
    · rw [inner_smul_right]
      exact mul_lt_of_lt_one_right (inv_pos.2 (D.N0 f)) (lt_of_le_of_ne (D.le g _) fun e => v2 ((D.eq g _).2 e))
  vertex v := by
    classical
    set u : E := ∑ f ∈ Finset.univ.filter (fun f => inc f v), D.ν f with hu
    have lt : ∀ w, w ≠ v → ⟪u, D.p w⟫ < ⟪u, D.p v⟫ := by
      intro w hw
      obtain ⟨f, f1, f2⟩ := D.vert v w hw
      rw [hu, sum_inner, sum_inner]
      refine Finset.sum_lt_sum (fun g hg => ?_) ⟨f, by simpa using f1, ?_⟩
      · rw [(D.eq g v).1 (by simpa using hg)]; exact D.le g w
      · rw [(D.eq f v).1 f1]; exact lt_of_le_of_ne (D.le f w) fun e => f2 ((D.eq f w).2 e)
    by_cases ne : ∃ w, w ≠ v
    · haveI : Nonempty {w // w ≠ v} := ⟨⟨_, ne.choose_spec⟩⟩
      obtain ⟨⟨w, hw⟩, hm⟩ := Finite.exists_max fun w : {w // w ≠ v} => ⟪u, D.p w⟫
      have := lt w hw
      refine ⟨u, (⟪u, D.p w⟫ + ⟪u, D.p v⟫) / 2, by linarith, fun x hx => ?_⟩
      have := hm ⟨x, hx⟩; simp only at this; linarith
    · push Not at ne
      exact ⟨u, ⟪u, D.p v⟫ - 1, by linarith, fun w hw => absurd (ne w) hw⟩
  inc_iff := D.eq

variable (z0 : (0:E) ∈ convexHull ℝ (range D.p))

theorem inside0 (f : F) : ⟪(D.real z0).a f, (0:E)⟫ < (D.real z0).b f := by
  rw [inner_zero_right]; exact one_pos

theorem cone_max (f : F) {x : E} : x ∈ (D.real z0).cone 0 f ↔ 0 < ⟪D.ν f, x⟫ ∧ ∀ g, ⟪D.ν g, x⟫ ≤ ⟪D.ν f, x⟫ := by
  rw [(D.real z0).cone_iff (D.inside0 z0)]
  change (0 < ⟪D.ν f, x⟫ ∧ ∀ g, ⟪D.ν g, x⟫ * (1 - ⟪D.ν f, 0⟫) ≤ ⟪D.ν f, x⟫ * (1 - ⟪D.ν g, 0⟫)) ↔ _
  simp

theorem fan_mem (f : F) (i) {α β γ : ℝ} (a : 0 ≤ α) (b : 0 ≤ β) (c : 0 ≤ γ) :
    ∀ g, ⟪D.ν g, α • D.o f + β • D.q f i + γ • D.q f (i + 1)⟫ ≤ ⟪D.ν f, α • D.o f + β • D.q f i + γ • D.q f (i + 1)⟫ := by
  intro g
  have go : ⟪D.ν g, D.o f⟫ ≤ 1 := by
    rw [← D.ν_o f, o, inner_sum, inner_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [inner_smul_right, inner_smul_right, D.ν_q]
    exact mul_le_mul_of_nonneg_left (D.le g _) (by positivity)
  simp only [inner_add_right, inner_smul_right, D.ν_q, D.ν_o]
  have := mul_le_mul_of_nonneg_left go a
  have := mul_le_mul_of_nonneg_left (D.le g (D.c f i)) b
  have := mul_le_mul_of_nonneg_left (D.le g (D.c f (i + 1))) c
  simp only [q]; linarith

theorem e_fan (f : F) (i j) {α β γ : ℝ} (b : 0 ≤ β) (c : 0 ≤ γ) :
    ⟪D.e f i, α • D.o f + β • D.q f i + γ • D.q f (i + 1)⟫ ≤ ⟪D.e f j, α • D.o f + β • D.q f i + γ • D.q f (i + 1)⟫ := by
  simp only [inner_add_right, inner_smul_right, e_o, (D.e_zero f i).1, (D.e_zero f i).2]
  have := mul_nonneg b (D.e_nonneg f j i)
  have := mul_nonneg c (D.e_nonneg f j (i + 1))
  linarith

/-- the three vectors of a piece of the fan are independent -/
theorem det_ne (f i) : det (D.o f) (D.q f i) (D.q f (i + 1)) ≠ 0 := by
  intro h
  -- a non-zero vector perpendicular to all three would have to vanish
  have z := D.e_zero f i
  have z1 := D.e_zero f (i + 1)
  have z2 := D.e_zero f (i - 1)
  rw [sub_add_cancel] at z2
  have q1 : 0 < ⟪D.e f (i + 1) - D.e f i, D.q f i⟫ := by
    rw [inner_sub_left, z.1, sub_zero]; exact D.e_pos f _ _ (D.ne1 f i)
  have q3 : 0 < ⟪D.e f (i - 1) - D.e f i, D.q f (i + 1)⟫ := by
    rw [inner_sub_left, z.2, sub_zero]; exact D.e_pos f _ _ (D.ne2 f i)
  obtain ⟨β, α, γ, e, -, -, -⟩ := lp (A := D.q f i) (B := D.o f) (D := D.q f (i + 1))
    q1 (by rw [inner_sub_left, e_o, e_o, sub_self]) (by rw [inner_sub_left, z.2, z1.1, sub_self])
    (by rw [e_o]; norm_num : 0 < ⟪D.e f i, D.o f⟫) z.1 z.2 q3 (by rw [inner_sub_left, z.1, z2.2, sub_self])
    (by rw [inner_sub_left, e_o, e_o, sub_self]) (cr (D.o f) (D.q f i))
  have h0 : cr (D.o f) (D.q f i) = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    nth_rw 2 [e]
    have k1 : ⟪cr (D.o f) (D.q f i), D.o f⟫ = 0 := by rw [cr_inn]; ring
    have k2 : ⟪cr (D.o f) (D.q f i), D.q f i⟫ = 0 := by rw [cr_inn]; ring
    simp only [inner_add_right, inner_smul_right, k1, k2, show ⟪cr (D.o f) (D.q f i), D.q f (i + 1)⟫ = 0 from h]; ring
  -- then o and q i are parallel, against e
  have g : ‖D.o f‖ ^ 2 * ‖D.q f i‖ ^ 2 = ⟪D.o f, D.q f i⟫ ^ 2 := by
    have := cr_cr (D.o f) (D.q f i) (D.o f) (D.q f i)
    rw [h0, inner_zero_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm (D.o f) (D.q f i)] at this
    linear_combination -this
  have o0 : D.o f ≠ 0 := by rintro z; have := D.ν_o f; rw [z, inner_zero_right] at this; exact zero_ne_one this
  have par : ‖D.o f‖ ^ 2 • D.q f i - ⟪D.o f, D.q f i⟫ • D.o f = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, conj_trivial,
      real_inner_comm (D.o f) (D.q f i)]
    linear_combination ‖D.o f‖ ^ 2 * g
  have a := congrArg (fun x => ⟪D.e f i, x⟫) par
  have b := congrArg (fun x => ⟪D.ν f, x⟫) par
  simp only [inner_sub_right, inner_smul_right, e_o, z.1, D.ν_q, D.ν_o, inner_zero_right] at a b
  have : 0 < ‖D.o f‖ ^ 2 := by positivity
  linarith

/-- **The solid angle of a face**, cut into triangles around its centre. -/
theorem solid_fan (f : F) : (D.real z0).solid 0 f = ∑ i, ang (cone3 (D.o f) (D.q f i) (D.q f (i + 1))) := by
  have inj : Function.Injective fun i => -(D.e f i) := by
    intro i j h
    have h : D.e f i = D.e f j := neg_injective h
    by_contra ne
    have z := D.e_zero f i
    rw [h] at z
    have a : i = j ∨ i = j + 1 := by by_contra c; exact (D.e_pos f j i c).ne' z.1
    have b : i + 1 = j ∨ i + 1 = j + 1 := by by_contra c; exact (D.e_pos f j _ c).ne' z.2
    have a : i = j + 1 := a.resolve_left ne
    rcases b with b | b
    · exact D.small f (m := 2) (by omega) (by omega) (by omega) (by push_cast; linear_combination b - a)
    · exact ne (add_right_cancel b)
  have mC : MeasurableSet ((D.real z0).cone 0 f) := by
    have : (D.real z0).cone 0 f = {x | 0 < ⟪D.ν f, x⟫} ∩ ⋂ g, {x | ⟪D.ν g, x⟫ ≤ ⟪D.ν f, x⟫} := by
      ext x; rw [D.cone_max z0]; simp
    rw [this]
    exact (isOpen_lt continuous_const (by fun_prop)).measurableSet.inter
      (isClosed_iInter fun g => isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  rw [Realization.solid_eq, partition _ inj mC]
  refine Finset.sum_congr rfl fun i _ => ?_
  -- the piece lies between the open and the closed cone
  have key : ∀ᵐ x : E, x ∈ (D.real z0).cone 0 f ∩ {x | ∀ j, j ≠ i → ⟪-(D.e f j), x⟫ < ⟪-(D.e f i), x⟫} ↔
      x ∈ cone3 (D.o f) (D.q f i) (D.q f (i + 1)) := by
    have ne : ∀ j, ∀ᵐ x : E, j ≠ i → ⟪D.e f j, x⟫ ≠ ⟪D.e f i, x⟫ := by
      intro j
      by_cases h : j = i
      · exact Eventually.of_forall fun x k => absurd h k
      · have h0 := null_perp (sub_ne_zero.2 fun k => h (inj (congrArg Neg.neg k)))
        rw [← compl_compl {x : E | ⟪D.e f j - D.e f i, x⟫ = 0}] at h0
        have h1 : ∀ᵐ x : E, ⟪D.e f j - D.e f i, x⟫ ≠ 0 := h0
        filter_upwards [h1] with x hx _ k
        exact hx (by rw [inner_sub_left, k, sub_self])
    filter_upwards [ae_all_iff.2 ne] with x hx
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨p, m⟩ := (D.cone_max z0 f).1 h1
      have h2 : ∀ j, ⟪D.e f i, x⟫ ≤ ⟪D.e f j, x⟫ := fun j => by
        by_cases h : j = i
        · rw [h]
        · have := h2 j h; rw [inner_neg_left, inner_neg_left] at this; linarith
      refine ⟨by rintro rfl; rw [inner_zero_right] at p; exact lt_irrefl _ p, ?_⟩
      obtain ⟨α, β, γ, a, b, c, e⟩ := D.sector f i (by rw [l, inner_sub_left]; linarith [m (D.nb f i)]) h2
      exact ⟨α, β, γ, a, b, c, e⟩
    · rintro ⟨x0, α, β, γ, a, b, c, rfl⟩
      refine ⟨(D.cone_max z0 f).2 ⟨?_, D.fan_mem f i a b c⟩, fun j hj => ?_⟩
      · simp only [inner_add_right, inner_smul_right, D.ν_q, D.ν_o, mul_one]
        refine lt_of_le_of_ne (by positivity) fun h => x0 ?_
        have : α = 0 ∧ β = 0 ∧ γ = 0 := ⟨by linarith, by linarith, by linarith⟩
        rw [this.1, this.2.1, this.2.2]; simp
      · rw [inner_neg_left, inner_neg_left]
        have := lt_of_le_of_ne (D.e_fan f i j (α := α) b c) (Ne.symm (hx j hj)); linarith
  refine ang_congr ?_
  filter_upwards [key] with x hx using propext hx
end Frame
end Realize
