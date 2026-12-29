/-
  Proposition 4.2.
-/
import EKR.Vertices
set_option linter.all false
set_option linter.deprecated false

open Set Filter Topology
open scoped RealInnerProductSpace
namespace Realize
variable {F V : Type} {inc : F → V → Prop}
namespace Realization
variable (R : Realization inc)

/-- the dual point of a face, seen from q -/
noncomputable def dual (q : E) (f : F) : E := (R.b f - ⟪R.a f, q⟫)⁻¹ • R.a f

theorem dual_vertex {q : E} (hq : ∀ f, ⟪R.a f, q⟫ < R.b f) (f : F) (v : V) :
    ⟪R.dual q f, R.p v - q⟫ ≤ 1 ∧ (⟪R.dual q f, R.p v - q⟫ = 1 ↔ inc f v) := by
  have d := sub_pos.2 (hq f)
  rw [dual, inner_smul_left, inner_sub_right]
  simp only [conj_trivial]
  constructor
  · rw [inv_mul_le_iff₀ d]; linarith [R.le_b f v]
  · rw [inv_mul_eq_iff_eq_mul₀ d.ne', R.inc_iff]
    constructor <;> intro h <;> linarith

/-- every dual point is cut off from the others by a plane -/
theorem dual_exposed {q : E} (hq : ∀ f, ⟪R.a f, q⟫ < R.b f) (f : F) :
    ∃ x : E, ⟪x, R.dual q f⟫ = 1 ∧ ∀ g, g ≠ f → ⟪x, R.dual q g⟫ < 1 := by
  obtain ⟨x, hx, hx'⟩ := R.facet f
  refine ⟨x - q, ?_, fun g hg => ?_⟩
  · have d := sub_pos.2 (hq f)
    rw [dual, inner_smul_right, real_inner_comm (R.a f) (x - q), inner_sub_right, hx, inv_mul_cancel₀ d.ne']
  · have d := sub_pos.2 (hq g)
    rw [dual, inner_smul_right, real_inner_comm (R.a g) (x - q), inner_sub_right, inv_mul_lt_iff₀ d]
    linarith [hx' g hg]

/-- three points that are each cut off from the others are not on a line -/
theorem dual_not_collinear {q : E} (hq : ∀ f, ⟪R.a f, q⟫ < R.b f) {f g h : F} (fg : f ≠ g)
    (fh : f ≠ h) (gh : g ≠ h) {α β : ℝ}
    (e : α • (R.dual q g - R.dual q f) + β • (R.dual q h - R.dual q f) = 0) : α = 0 ∧ β = 0 := by
  have key : ∀ u : E, α * (⟪u, R.dual q g⟫ - ⟪u, R.dual q f⟫) + β * (⟪u, R.dual q h⟫ - ⟪u, R.dual q f⟫) = 0 := by
    intro u
    have := congrArg (fun z => ⟪u, z⟫) e
    simpa only [inner_add_right, inner_smul_right, inner_sub_right, inner_zero_right] using this
  obtain ⟨u1, a1, b1⟩ := R.dual_exposed hq f
  obtain ⟨u2, a2, b2⟩ := R.dual_exposed hq g
  obtain ⟨u3, a3, b3⟩ := R.dual_exposed hq h
  have e1 := key u1; have e2 := key u2; have e3 := key u3
  have p1 := b1 g fg.symm; have p2 := b1 h fh.symm
  have q1 := b2 f fg; have q2 := b2 h gh.symm
  have r1 := b3 f fh; have r2 := b3 g gh
  rw [a1] at e1; rw [a2] at e2; rw [a3] at e3
  have z : α = 0 := by
    rcases lt_trichotomy α 0 with a | a | a
    · exfalso
      have b0 : 0 < β := by
        by_contra c; push Not at c
        have := mul_pos_of_neg_of_neg a (sub_neg.2 p1)
        have := mul_nonneg_of_nonpos_of_nonpos c (sub_neg.2 p2).le; linarith
      have s1 : 0 < α + β := by
        by_contra c; push Not at c
        have := mul_pos b0 (sub_pos.2 q2); have := mul_nonneg_of_nonpos_of_nonpos c (sub_neg.2 q1).le; linarith
      have := mul_pos s1 (sub_pos.2 r1); have := mul_neg_of_neg_of_pos a (sub_pos.2 r2); linarith
    · exact a
    · exfalso
      have b0 : β < 0 := by
        by_contra c; push Not at c
        have := mul_neg_of_pos_of_neg a (sub_neg.2 p1)
        have := mul_nonpos_of_nonneg_of_nonpos c (sub_neg.2 p2).le; linarith
      have s1 : 0 < α + β := by
        by_contra c; push Not at c
        have := mul_pos a (sub_pos.2 r2); have := mul_nonneg_of_nonpos_of_nonpos c (sub_neg.2 r1).le; linarith
      have := mul_pos s1 (sub_pos.2 q1); have := mul_neg_of_neg_of_pos b0 (sub_pos.2 q2); linarith
  refine ⟨z, ?_⟩
  subst z
  rw [zero_mul, zero_add] at e1
  exact (mul_eq_zero.1 e1).resolve_right (sub_neg.2 p2).ne

include R in
/-- at most two faces contain two given vertices -/
theorem edge_two {v w : V} (hvw : v ≠ w) {f g h : F} (fg : f ≠ g) (fh : f ≠ h) (gh : g ≠ h)
    (hf : inc f v ∧ inc f w) (hg : inc g v ∧ inc g w) (hh : inc h v ∧ inc h w) : False := by
  obtain ⟨q, hq⟩ := R.inside
  have pv : ∀ k, inc k v → ⟪R.p v - q, R.dual q k⟫ = 1 := fun k hk => by
    rw [real_inner_comm]; exact (R.dual_vertex hq k v).2.2 hk
  have pw : ∀ k, inc k w → ⟪R.p w - q, R.dual q k⟫ = 1 := fun k hk => by
    rw [real_inner_comm]; exact (R.dual_vertex hq k w).2.2 hk
  -- p v - q and p w - q are independent
  have ind : ∀ α β : ℝ, α • (R.p v - q) + β • (R.p w - q) = 0 → α = 0 ∧ β = 0 := by
    intro α β e
    have h1 := congrArg (fun z => ⟪z, R.dual q f⟫) e
    simp only [inner_add_left, inner_smul_left, conj_trivial, pv f hf.1, pw f hf.2, inner_zero_left, mul_one] at h1
    obtain ⟨u, k, u1, u2⟩ := R.vertex v
    have ub := u2 w hvw.symm
    have h2 := congrArg (fun z => ⟪u, z⟫) e
    have : β = -α := by linarith
    subst this
    simp only [inner_add_right, inner_smul_right, inner_sub_right, inner_zero_right] at h2
    have : α * (⟪u, R.p v⟫ - ⟪u, R.p w⟫) = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_right (by linarith)
    subst this; simp
  -- both differences are perpendicular to both: they are parallel
  by_contra
  have L : ¬ ∃ n : E, n ≠ 0 ∧ False := by rintro ⟨_, _, h⟩; exact h
  set d₁ := R.dual q g - R.dual q f
  set d₂ := R.dual q h - R.dual q f
  have k : LinearMap.ker ((innerₛₗ ℝ (R.p v - q)).prod (innerₛₗ ℝ (R.p w - q))) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  have m1 : ⟪R.p v - q, d₁⟫ = 0 := by rw [inner_sub_right, pv g hg.1, pv f hf.1, sub_self]
  have m2 : ⟪R.p w - q, d₁⟫ = 0 := by rw [inner_sub_right, pw g hg.2, pw f hf.2, sub_self]
  have m3 : ⟪R.p v - q, d₂⟫ = 0 := by rw [inner_sub_right, pv h hh.1, pv f hf.1, sub_self]
  have m4 : ⟪R.p w - q, d₂⟫ = 0 := by rw [inner_sub_right, pw h hh.2, pw f hf.2, sub_self]
  have sp := span3 (e₁ := R.p v - q) (e₂ := R.p w - q) (e₃ := d₁) (by
    intro α β γ e
    have h1 := congrArg (fun z => ⟪z, d₁⟫) e
    simp only [inner_add_left, inner_smul_left, conj_trivial, m1, m2, mul_zero, zero_add, inner_zero_left] at h1
    have n0 : d₁ ≠ 0 := by
      intro z
      have := R.dual_not_collinear hq fg fh gh (α := 1) (β := 0) (by
        change (1:ℝ) • d₁ + (0:ℝ) • d₂ = 0; rw [z]; simp)
      exact one_ne_zero this.1
    have c0 : γ = 0 := (mul_eq_zero.1 h1).resolve_right (inner_self_ne_zero.2 n0)
    subst c0
    rw [zero_smul, add_zero] at e
    obtain ⟨a, b⟩ := ind α β e
    exact ⟨a, b, rfl⟩)
  obtain ⟨α, β, γ, e⟩ := sp d₂
  have z : α • (R.p v - q) + β • (R.p w - q) = 0 := by
    have : α • (R.p v - q) + β • (R.p w - q) = d₂ - γ • d₁ := by rw [e]; abel
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    nth_rw 2 [this]
    simp only [inner_add_left, inner_smul_left, inner_sub_right, inner_smul_right, m1, m2, m3, m4]
    simp
  rw [z, zero_add] at e
  have := R.dual_not_collinear hq fg fh gh (α := -γ) (β := 1) (by
    change (-γ) • d₁ + (1:ℝ) • d₂ = 0; rw [e]; module)
  exact one_ne_zero this.2

/-- two faces share an edge when they have two common vertices -/
def Adj (inc : F → V → Prop) (f g : F) : Prop := ∃ v w, v ≠ w ∧ (inc f v ∧ inc f w) ∧ inc g v ∧ inc g w

include R in
/-- **Proposition 4.2, first claim**: five different faces cannot pairwise share an edge. -/
theorem no_five (k : Fin 5 → F) (inj : Function.Injective k)
    (h : ∀ i j, i ≠ j → Adj inc (k i) (k j)) : False := by
  obtain ⟨q, hq⟩ := R.inside
  set y : Fin 5 → E := fun i => R.dual q (k i) with hy
  have dep : ¬ AffineIndependent ℝ y := by
    intro ai
    have := ai.card_le_finrank_succ
    have h2 := Submodule.finrank_le (vectorSpan ℝ (range y))
    simp at this h2
    omega
  obtain ⟨I, x, x1, x2⟩ := Convex.radon_partition dep
  classical
  -- write a point of a hull as a combination with weights on the index set
  have comb : ∀ J : Set (Fin 5), x ∈ convexHull ℝ (y '' J) → ∃ c : Fin 5 → ℝ, (∀ i, 0 ≤ c i) ∧
      (∀ i, i ∉ J → c i = 0) ∧ ∑ i, c i = 1 ∧ ∑ i, c i • y i = x := by
    intro J hx
    have sub : convexHull ℝ (y '' J) ⊆ {x | ∃ c : Fin 5 → ℝ, (∀ i, 0 ≤ c i) ∧
      (∀ i, i ∉ J → c i = 0) ∧ ∑ i, c i = 1 ∧ ∑ i, c i • y i = x} := by
      refine convexHull_min ?_ ?_
      · rintro _ ⟨i, hi, rfl⟩
        refine ⟨Pi.single i 1, fun j => ?_, fun j hj => ?_, by simp, ?_⟩
        · by_cases e : j = i
          · subst e; simp
          · simp [e]
        · rw [Pi.single_eq_of_ne]; rintro rfl; exact hj hi
        · simp [Pi.single_apply, ite_smul]
      · rintro _ ⟨c, c1, c2, c3, rfl⟩ _ ⟨d, d1, d2, d3, rfl⟩ α β ha hb hab
        refine ⟨fun i => α * c i + β * d i, fun i => by have := c1 i; have := d1 i; positivity,
          fun i hi => by beta_reduce; rw [c2 i hi, d2 i hi]; ring, ?_, ?_⟩
        · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, c3, d3]; linarith
        · simp only [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
    exact sub hx
  obtain ⟨c, c1, c2, c3, c4⟩ := comb I x1
  obtain ⟨d, d1, d2, d3, d4⟩ := comb Iᶜ x2
  -- a functional that is at most 1 on all points: the supports agree on where it is 1
  have push : ∀ (l : E) (J K : Set (Fin 5)) (c d : Fin 5 → ℝ), (∀ i, 0 ≤ c i) → (∀ i, 0 ≤ d i) →
      (∀ i, i ∉ J → c i = 0) → ∑ i, c i = 1 → ∑ i, d i = 1 → ∑ i, c i • y i = ∑ i, d i • y i →
      (∀ i, ⟪l, y i⟫ ≤ 1) → (∀ i ∈ J, ⟪l, y i⟫ = 1) → ∀ i, d i ≠ 0 → ⟪l, y i⟫ = 1 := by
    intro l J K c d c1 d1 c2 c3 d3 e h1 h2 i hi
    have e1 := congrArg (fun z => ⟪l, z⟫) e
    simp only [inner_sum, inner_smul_right] at e1
    have e2 : ∑ i, c i * ⟪l, y i⟫ = 1 := by
      rw [← c3]; refine Finset.sum_congr rfl fun i _ => ?_
      by_cases m : i ∈ J
      · rw [h2 i m, mul_one]
      · rw [c2 i m, zero_mul]
    rw [e2] at e1
    have e3 : ∑ i, d i * (1 - ⟪l, y i⟫) = 0 := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib]; rw [← e1, d3, sub_self]
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (d1 i) (sub_nonneg.2 (h1 i))).1 e3 i (Finset.mem_univ i)
    linarith [(mul_eq_zero.1 this).resolve_left hi]
  -- if one part has at most two indices we get a contradiction
  have main : ∀ (J : Set (Fin 5)) (c d : Fin 5 → ℝ), (∀ i, 0 ≤ c i) → (∀ i, 0 ≤ d i) →
      (∀ i, i ∉ J → c i = 0) → (∀ i, i ∈ J → d i = 0) → ∑ i, c i = 1 → ∑ i, d i = 1 →
      ∑ i, c i • y i = ∑ i, d i • y i → (∃ a b, a ≠ b ∧ J ⊆ {a, b}) → False := by
    rintro J c d c1 d1 c2 d2 c3 d3 e ⟨a, b, ab, hJ⟩
    obtain ⟨v, w, vw, ⟨av, aw⟩, bv, bw⟩ := h a b ab
    have K : ∀ z : V, inc (k a) z → inc (k b) z → ∀ i, d i ≠ 0 → inc (k i) z := by
      intro z az bz i hi
      have := push (R.p z - q) J J c d c1 d1 c2 c3 d3 e
        (fun i => by rw [real_inner_comm]; exact (R.dual_vertex hq (k i) z).1)
        (fun i hi => by
          rw [real_inner_comm]
          rcases hJ hi with rfl | rfl
          · exact (R.dual_vertex hq _ z).2.2 az
          · exact (R.dual_vertex hq _ z).2.2 bz) i hi
      rw [real_inner_comm] at this
      exact (R.dual_vertex hq (k i) z).2.1 this
    obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
      by_contra c; push Not at c
      rw [Finset.sum_eq_zero fun i _ => c i] at d3; exact zero_ne_one d3
    -- c is supported on {a,b}; if i is a or b it must be off J
    by_cases ia : i = a ∨ i = b
    · -- then J has at most one element, and that point is a combination of the others
      obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
        by_contra c'; push Not at c'
        rw [Finset.sum_eq_zero fun i _ => c' i] at c3; exact zero_ne_one c3
      have jJ : j ∈ J := by by_contra m; exact hj (c2 j m)
      have only : ∀ m, m ≠ j → c m = 0 := by
        intro m hm
        by_contra hm'
        have mJ : m ∈ J := by by_contra m'; exact hm' (c2 m m')
        have i' : i ∉ J := fun m' => hi (d2 i m')
        have a1 := hJ jJ; have a2 := hJ mJ
        simp only [mem_insert_iff, mem_singleton_iff] at a1 a2
        rcases a1 with rfl | rfl <;> rcases a2 with rfl | rfl <;> rcases ia with rfl | rfl <;>
          first | exact hm rfl | exact i' jJ | exact i' mJ
      obtain ⟨l, l1, l2⟩ := R.dual_exposed hq (k j)
      have := push l {j} {j} c d c1 d1 (fun m hm => only m hm) c3 d3 e
        (fun m => by
          by_cases mj : m = j
          · subst mj; exact l1.le
          · exact (l2 _ fun e => mj (inj e)).le)
        (fun m hm => by rw [mem_singleton_iff.1 hm]; exact l1) i hi
      have ij : i ≠ j := fun e => hi (d2 i (e ▸ jJ))
      exact absurd this (l2 _ fun e => ij (inj e)).ne
    · push Not at ia
      exact R.edge_two vw (fun e => ab (inj e)) (fun e => ia.1 (inj e).symm) (fun e => ia.2 (inj e).symm)
        ⟨av, aw⟩ ⟨bv, bw⟩ ⟨K v av bv i hi, K w aw bw i hi⟩
  -- one of I, Iᶜ has at most two elements
  have two : ∀ I : Finset (Fin 5), (∃ a b : Fin 5, a ≠ b ∧ I ⊆ {a, b}) ∨ (∃ a b : Fin 5, a ≠ b ∧ Iᶜ ⊆ {a, b}) := by decide
  rcases two I.toFinset with ⟨a, b, ab, s⟩ | ⟨a, b, ab, s⟩
  · refine main I c d c1 d1 c2 (fun i hi => d2 i (not_not.2 hi)) c3 d3 (c4.trans d4.symm) ⟨a, b, ab, fun i hi => ?_⟩
    simpa using s (mem_toFinset.2 hi)
  · refine main Iᶜ d c d1 c1 d2 (fun i hi => c2 i hi) d3 c3 (d4.trans c4.symm) ⟨a, b, ab, fun i hi => ?_⟩
    have : i ∈ (I.toFinset)ᶜ := by simpa using hi
    simpa using s this

/-- every vertex lies on exactly three faces -/
def Simple [Fintype F] (inc : F → V → Prop) [∀ f v, Decidable (inc f v)] : Prop :=
  ∀ v, (Finset.univ.filter fun f => inc f v).card = 3

/-- a strict bound at the common vertices of two faces holds on their intersection -/
theorem face2_lt {f g : F} {c : E} {h : ℝ} (hw : ∀ w, inc f w → inc g w → ⟪c, R.p w⟫ < h) {x : E}
    (hx : x ∈ R.face f) (hx' : x ∈ R.face g) : ⟪c, x⟫ < h := by
  have cv : Convex ℝ {x : E | (⟪R.a f, x⟫ ≤ R.b f ∧ ⟪R.a g, x⟫ ≤ R.b g) ∧
      (⟪R.a f, x⟫ = R.b f → ⟪R.a g, x⟫ = R.b g → ⟪c, x⟫ < h)} := by
    rw [convex_iff_openSegment_subset]
    rintro x ⟨⟨x1, x3⟩, x2⟩ y ⟨⟨y1, y3⟩, y2⟩ _ ⟨α, β, ha, hb, hab, rfl⟩
    simp only [mem_setOf_eq, inner_add_right, inner_smul_right]
    have k1 := mul_nonneg ha.le (sub_nonneg.2 x1)
    have k2 := mul_nonneg hb.le (sub_nonneg.2 y1)
    have k3 := mul_nonneg ha.le (sub_nonneg.2 x3)
    have k4 := mul_nonneg hb.le (sub_nonneg.2 y3)
    have k5 : α * R.b f + β * R.b f = R.b f := by rw [← add_mul, hab, one_mul]
    have k6 : α * R.b g + β * R.b g = R.b g := by rw [← add_mul, hab, one_mul]
    refine ⟨⟨by linarith, by linarith⟩, fun e e' => ?_⟩
    have z1 := (mul_eq_zero.1 (by linarith : α * (R.b f - ⟪R.a f, x⟫) = 0)).resolve_left ha.ne'
    have z2 := (mul_eq_zero.1 (by linarith : β * (R.b f - ⟪R.a f, y⟫) = 0)).resolve_left hb.ne'
    have z3 := (mul_eq_zero.1 (by linarith : α * (R.b g - ⟪R.a g, x⟫) = 0)).resolve_left ha.ne'
    have z4 := (mul_eq_zero.1 (by linarith : β * (R.b g - ⟪R.a g, y⟫) = 0)).resolve_left hb.ne'
    have w1 := x2 (by linarith) (by linarith)
    have w2 := y2 (by linarith) (by linarith)
    have := mul_lt_mul_of_pos_left w1 ha
    have := mul_lt_mul_of_pos_left w2 hb
    have : α * h + β * h = h := by rw [← add_mul, hab, one_mul]
    linarith
  have := convexHull_min (by
    rintro _ ⟨w, rfl⟩
    exact ⟨⟨R.le_b f w, R.le_b g w⟩, fun e e' => hw w ((R.inc_iff f w).2 e) ((R.inc_iff g w).2 e')⟩) cv hx.1
  exact this.2 hx.2 hx'.2

include R in
/-- In a simple polytope two faces with a common vertex share an edge. -/
theorem simple_adj [Fintype F] [∀ f v, Decidable (inc f v)] (hs : Simple inc) {f g : F} (fg : f ≠ g)
    {v : V} (hf : inc f v) (hg : inc g v) : Adj inc f g := by
  classical
  by_contra c
  have only : ∀ w, inc f w → inc g w → w = v := by
    intro w a b
    by_contra ne
    exact c ⟨v, w, Ne.symm ne, ⟨hf, a⟩, hg, b⟩
  -- the third face at v
  obtain ⟨k, hk⟩ : ∃ k, ∀ x, inc x v → x = f ∨ x = g ∨ x = k := by
    have h3 := hs v
    have m1 : f ∈ (Finset.univ.filter fun f => inc f v) := by simpa using hf
    have m2 : g ∈ (Finset.univ.filter fun f => inc f v).erase f :=
      Finset.mem_erase.2 ⟨fg.symm, by simpa using hg⟩
    have : (((Finset.univ.filter fun f => inc f v).erase f).erase g).card = 1 := by
      rw [Finset.card_erase_of_mem m2, Finset.card_erase_of_mem m1, h3]
    obtain ⟨k, hk⟩ := Finset.card_eq_one.1 this
    refine ⟨k, fun x hx => ?_⟩
    by_cases a : x = f
    · exact Or.inl a
    by_cases b : x = g
    · exact Or.inr (Or.inl b)
    have : x ∈ ((Finset.univ.filter fun f => inc f v).erase f).erase g := by simp [a, b, hx]
    rw [hk, Finset.mem_singleton] at this
    exact Or.inr (Or.inr this)
  obtain ⟨n', hn', n1', n2'⟩ := perp (R.a f) (R.a g)
  obtain ⟨n, hn, n1, n2, n3⟩ : ∃ n : E, ‖n‖ = 1 ∧ ⟪R.a f, n⟫ = 0 ∧ ⟪R.a g, n⟫ = 0 ∧ ⟪R.a k, n⟫ ≤ 0 := by
    rcases le_total ⟪R.a k, n'⟫ 0 with h | h
    · exact ⟨n', hn', by rw [real_inner_comm, n1'], by rw [real_inner_comm, n2'], h⟩
    · exact ⟨-n', by rw [norm_neg, hn'], by rw [inner_neg_right, real_inner_comm, n1', neg_zero],
        by rw [inner_neg_right, real_inner_comm, n2', neg_zero], by rw [inner_neg_right]; linarith⟩
  have ev : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x, ⟪R.a x, R.p v + t • n⟫ ≤ R.b x := by
    rw [eventually_all]; intro x
    by_cases hx : inc x v
    · filter_upwards [eventually_mem_nhdsWithin] with t (t0 : 0 < t)
      rw [inner_add_right, inner_smul_right, R.eq_b hx]
      rcases hk x hx with rfl | rfl | rfl
      · rw [n1]; linarith
      · rw [n2]; linarith
      · have := mul_nonpos_of_nonneg_of_nonpos t0.le n3; linarith
    · have : Continuous fun t : ℝ => ⟪R.a x, R.p v + t • n⟫ := by fun_prop
      have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      exact (this.eventually_lt_const (by simpa using R.lt_b hx)).mono fun _ h => h.le
  obtain ⟨t, ht, t0⟩ := (ev.and (eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0))).exists
  have t0 : 0 < t := t0
  have x1 : R.p v + t • n ∈ R.face f := R.mem_face.2 ⟨ht, by rw [inner_add_right, inner_smul_right, n1, R.eq_b hf]; ring⟩
  have x2 : R.p v + t • n ∈ R.face g := R.mem_face.2 ⟨ht, by rw [inner_add_right, inner_smul_right, n2, R.eq_b hg]; ring⟩
  have := R.face2_lt (c := n) (h := ⟪n, R.p v⟫ + t) (fun w a b => by rw [only w a b]; linarith) x1 x2
  rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hn] at this
  linarith

include R in
/-- **Proposition 4.2**: in a simple polytope two different faces meet exactly when they share an
edge, stars have three faces, and every optimal family has three or four faces that pairwise
share an edge and lies in no larger intersecting family. -/
theorem simple_types [Fintype F] [DecidableEq F] [∀ f v, Decidable (inc f v)] [Nonempty V]
    (hs : Simple inc) :
    (∀ f g, f ≠ g → ((∃ v, inc f v ∧ inc g v) ↔ Adj inc f g)) ∧
    (∀ v, (star inc v).card = 3) ∧
    ∀ w : F → ℝ, (∀ f, 0 < w f) → ∀ A, Optimal inc w A →
      (A.card = 3 ∨ A.card = 4) ∧ (∀ f ∈ A, ∀ g ∈ A, f ≠ g → Adj inc f g) ∧
      ∀ B, Intersecting inc B → A ⊆ B → B = A := by
  have adj : ∀ f g, f ≠ g → ((∃ v, inc f v ∧ inc g v) ↔ Adj inc f g) := fun f g fg =>
    ⟨fun ⟨v, a, b⟩ => R.simple_adj hs fg a b, fun ⟨v, _, _, a, b⟩ => ⟨v, a.1, b.1⟩⟩
  have s3 : ∀ v, (star inc v).card = 3 := hs
  refine ⟨adj, s3, fun w hw A hA => ?_⟩
  have pair : ∀ f ∈ A, ∀ g ∈ A, f ≠ g → Adj inc f g := fun f hf g hg fg => (adj f g fg).1 (hA.1 f hf g hg)
  have mx : ∀ B, Intersecting inc B → A ⊆ B → B = A := by
    intro B hB sub
    by_contra ne
    obtain ⟨f, f1, f2⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨sub, Ne.symm ne⟩)
    have := Finset.sum_lt_sum_of_subset (f := w) sub f1 f2 (hw f) (fun g _ _ => (hw g).le)
    have := hA.2 B hB
    unfold wt at this; linarith
  have le4 : A.card ≤ 4 := by
    by_contra c
    obtain ⟨T, hT, h5⟩ := Finset.exists_subset_card_eq (show 5 ≤ A.card by omega)
    let e := T.equivFinOfCardEq h5
    exact R.no_five (fun i => (e.symm i : F)) (fun i j h => e.symm.injective (Subtype.ext h))
      fun i j ij => pair _ (hT (e.symm i).2) _ (hT (e.symm j).2) fun h => ij (e.symm.injective (Subtype.ext h))
  have ge3 : 3 ≤ A.card := by
    by_contra c
    have inStar : ∃ v, A ⊆ star inc v := by
      have : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 := by omega
      rcases this with h | h | h
      · exact ⟨Classical.arbitrary V, by rw [Finset.card_eq_zero.1 h]; simp⟩
      · obtain ⟨f, rfl⟩ := Finset.card_eq_one.1 h
        obtain ⟨v, hv, -⟩ := hA.1 f (by simp) f (by simp)
        exact ⟨v, by simpa [star] using hv⟩
      · obtain ⟨f, g, -, rfl⟩ := Finset.card_eq_two.1 h
        obtain ⟨v, hv, hv'⟩ := hA.1 f (by simp) g (by simp)
        refine ⟨v, fun x hx => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simpa [star]
    obtain ⟨v, hv⟩ := inStar
    have := mx _ (star_intersecting v) hv
    have := s3 v
    rw [‹star inc v = A›] at this
    omega
  exact ⟨by omega, pair, mx⟩
end Realization
end Realize
