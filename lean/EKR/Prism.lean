/-
  Regular right prisms as solids.
-/
import EKR.Antiprism
set_option linter.all false
set_option linter.deprecated false

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Real
namespace Realize.Prism
open Realize.Ring
variable {n : ℕ} [NeZero n]

/-- `inl j` are the two bases, `inr i` the sides; side i contains the corners i and i+1 of both bases -/
def inc (n : ℕ) : Fin 2 ⊕ ZMod n → Fin 2 × ZMod n → Prop
  | .inl j, v => v.1 = j
  | .inr i, v => v.2 = i ∨ v.2 = i + 1
instance (n : ℕ) : ∀ f v, Decidable (inc n f v)
  | .inl _, _ => inferInstanceAs (Decidable (_ = _))
  | .inr _, _ => inferInstanceAs (Decidable (_ ∨ _))

def sg (j : Fin 2) : ℝ := if j = 0 then 1 else -1
theorem fin2 : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
theorem sg_sq (j : Fin 2) : sg j * sg j = 1 := by unfold sg; split_ifs <;> norm_num
theorem sg_cases (j k : Fin 2) : (j = k ∧ sg j * sg k = 1) ∨ (j ≠ k ∧ sg j * sg k = -1) := by
  fin_cases j <;> fin_cases k <;> simp [sg]

noncomputable def pt (n : ℕ) [NeZero n] (r h : ℝ) (v : Fin 2 × ZMod n) : E := !₂[r * C v.2, r * S v.2, h / 2 * sg v.1]
noncomputable def nor (n : ℕ) [NeZero n] : Fin 2 ⊕ ZMod n → E
  | .inl j => !₂[0, 0, sg j]
  | .inr i => !₂[C i + C (i + 1), S i + S (i + 1), 0]
noncomputable def off (n : ℕ) (r h : ℝ) : Fin 2 ⊕ ZMod n → ℝ
  | .inl _ => h / 2
  | .inr _ => r * (1 + Real.cos (2 * π / n))

variable {r h : ℝ} (hn : 3 ≤ n) (hr : 0 < r) (hh : 0 < h)
include hn

omit [NeZero n] in
theorem trig : 0 < Real.sin (2 * π / n) ∧ Real.cos (2 * π / n) < 1 ∧ 0 < 1 + Real.cos (2 * π / n) := by
  have n0 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have pp := Real.pi_pos
  have t0 : 0 < 2 * π / n := by positivity
  have t1 : 2 * π / n < π := by rw [div_lt_iff₀ (by linarith)]; nlinarith
  have s0 := Real.sin_pos_of_pos_of_lt_pi t0 t1
  have cs := Real.sin_sq_add_cos_sq (2 * π / n)
  have : 0 < Real.sin (2 * π / n) ^ 2 := by positivity
  refine ⟨s0, ?_, ?_⟩
  · by_contra c; push Not at c; nlinarith
  · by_contra c; push Not at c; nlinarith

omit [NeZero n] in
theorem ne_small {k : ℤ} (h1 : -2 ≤ k) (h2 : k ≤ 2) (h0 : k ≠ 0) : (k : ZMod n) ≠ 0 := by
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rintro ⟨m, hm⟩
  have hn' : (3:ℤ) ≤ n := by exact_mod_cast hn
  rcases lt_trichotomy m 0 with h | h | h
  · nlinarith
  · subst h; simp at hm; exact h0 hm
  · nlinarith

theorem C_le {c : ZMod n} (hc : c ≠ 0) : C c ≤ Real.cos (2 * π / n) := by
  by_cases a : c = 1
  · rw [a, one.1]
  by_cases b : c = -1
  · rw [b, (Ring.neg _).1, one.1]
  exact (cos_lt hc a b).le

theorem side_val (i k : ZMod n) (j : Fin 2) : ⟪nor n (.inr i), pt n r h (j, k)⟫ = r * (C (k - i) + C (k - i - 1)) := by
  rw [show k - i - 1 = k - (i + 1) by ring, (Ring.sub k i).1, (Ring.sub k (i + 1)).1, inn]; simp [nor, pt]; ring
theorem base_val (j j' : Fin 2) (k : ZMod n) : ⟪nor n (.inl j), pt n r h (j', k)⟫ = h / 2 * (sg j * sg j') := by
  rw [inn]; simp [nor, pt]; ring

include hr hh in
theorem val (f : Fin 2 ⊕ ZMod n) (v : Fin 2 × ZMod n) :
    ⟪nor n f, pt n r h v⟫ ≤ off n r h f ∧ (inc n f v ↔ ⟪nor n f, pt n r h v⟫ = off n r h f) := by
  obtain ⟨t1, t2, t3⟩ := trig hn
  obtain ⟨j', k⟩ := v
  rcases f with j | i
  · rw [base_val hn]
    change _ ≤ h / 2 ∧ (j' = j ↔ _ = h / 2)
    rcases sg_cases j j' with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e']
    · exact ⟨by linarith, fun _ => by ring, fun _ => e.symm⟩
    · exact ⟨by linarith, fun k => absurd k.symm e, fun k => by linarith⟩
  · rw [side_val hn]
    change _ ≤ r * (1 + Real.cos (2 * π / n)) ∧ ((k = i ∨ k = i + 1) ↔ _ = r * (1 + Real.cos (2 * π / n)))
    by_cases a : k = i
    · subst a
      rw [sub_self, zero_sub, Ring.zero.1, (Ring.neg _).1, one.1]
      exact ⟨le_rfl, fun _ => rfl, fun _ => Or.inl rfl⟩
    by_cases b : k = i + 1
    · subst b
      rw [show i + 1 - i = 1 by ring, sub_self, Ring.zero.1, one.1]
      exact ⟨by linarith, fun _ => by ring, fun _ => Or.inr rfl⟩
    have l1 := C_le hn (sub_ne_zero.2 a)
    have l2 := C_le hn (c := k - i - 1) (by rw [show k - i - 1 = k - (i + 1) by ring]; exact sub_ne_zero.2 b)
    have := mul_lt_mul_of_pos_left (by linarith : C (k - i) + C (k - i - 1) < 1 + Real.cos (2 * π / n)) hr
    exact ⟨this.le, fun h => (h.elim a b).elim, fun h => absurd h this.ne⟩

noncomputable def cen (h : ℝ) (j : Fin 2) : E := !₂[0, 0, h / 2 * sg j]

theorem cen_mem (j : Fin 2) : cen h j ∈ convexHull ℝ (range (pt n r h)) := by
  classical
  obtain ⟨t1, t2, t3⟩ := trig hn
  have shift : ∀ g : ZMod n → ℝ, ∑ c, g (c + 1) = ∑ c, g c := fun g =>
    Fintype.sum_equiv (Equiv.addRight 1) _ _ fun c => rfl
  have e1 := shift C
  have e2 := shift S
  simp only [fun c : ZMod n => (Ring.add c 1).1, fun c : ZMod n => (Ring.add c 1).2, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.sum_mul, one.1, one.2] at e1 e2
  set X := ∑ c : ZMod n, C c
  set Y := ∑ c : ZMod n, S c
  have cs := Real.sin_sq_add_cos_sq (2 * π / n)
  set c := Real.cos (2 * π / n)
  set s := Real.sin (2 * π / n)
  have q : X = 0 ∧ Y = 0 := by
    have k : 2 - 2 * c ≠ 0 := by linarith
    constructor
    · refine (mul_eq_zero.1 (?_ : (2 - 2 * c) * X = 0)).resolve_left k
      linear_combination (c - 1) * e1 + s * e2 - X * cs
    · refine (mul_eq_zero.1 (?_ : (2 - 2 * c) * Y = 0)).resolve_left k
      linear_combination (-s) * e1 + (c - 1) * e2 - Y * cs
  have N0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have : cen h j = ∑ c : ZMod n, (n : ℝ)⁻¹ • pt n r h (j, c) := by
    have ap : ∀ i : Fin 3, (∑ c : ZMod n, (n : ℝ)⁻¹ • pt n r h (j, c)) i = (n : ℝ)⁻¹ * ∑ c : ZMod n, pt n r h (j, c) i := by
      intro i
      have := map_sum (EuclideanSpace.proj (𝕜 := ℝ) i) (fun c : ZMod n => (n : ℝ)⁻¹ • pt n r h (j, c)) Finset.univ
      simp only [PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum] at this
      exact this
    ext i
    rw [ap]
    fin_cases i
    · have : ∑ c : ZMod n, pt n r h (j, c) 0 = r * X := by rw [Finset.mul_sum]; rfl
      simp only [Fin.zero_eta, this, q.1]; simp [cen]
    · have : ∑ c : ZMod n, pt n r h (j, c) 1 = r * Y := by rw [Finset.mul_sum]; rfl
      simp only [Fin.mk_one, this, q.2]; simp [cen]
    · have : ∑ c : ZMod n, pt n r h (j, c) 2 = n * (h / 2 * sg j) := by
        change ∑ _c : ZMod n, h / 2 * sg j = _
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ZMod.card]
      simp only [Fin.reduceFinMk, this]
      rw [inv_mul_cancel_left₀ N0.ne']; rfl
  rw [this]
  exact (convex_convexHull _ _).sum_mem (fun _ _ => by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ZMod.card, mul_inv_cancel₀ N0.ne'])
    fun c _ => subset_convexHull _ _ ⟨_, rfl⟩

theorem side_cen (i : ZMod n) (j : Fin 2) : ⟪nor n (.inr i), cen h j⟫ = 0 := by rw [inn]; simp [nor, cen]
theorem base_cen (j k : Fin 2) : ⟪nor n (.inl j), cen h k⟫ = h / 2 * (sg j * sg k) := by rw [inn]; simp [nor, cen]; ring

include hr hh in
theorem half_in_hull {x : E} (hx : ∀ f, ⟪nor n f, x⟫ ≤ off n r h f) : x ∈ convexHull ℝ (range (pt n r h)) := by
  obtain ⟨t1, t2, t3⟩ := trig hn
  have Kc := convex_convexHull ℝ (range (pt n r h))
  have mem : ∀ c, pt n r h c ∈ convexHull ℝ (range (pt n r h)) := fun c => subset_convexHull _ _ ⟨c, rfl⟩
  have cm := cen_mem (r := r) (h := h) hn
  have z0 : (0:E) ∈ convexHull ℝ (range (pt n r h)) := by
    have := Kc (cm 0) (cm 1) (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
    convert this using 1
    ext i; fin_cases i <;> simp [cen, sg]
  set b := r * (1 + Real.cos (2 * π / n)) with hb
  have b0 : 0 < b := by positivity
  have h2 : 0 < h / 2 := by positivity
  have V := val hn hr hh
  have eq : ∀ {f v}, inc n f v → ⟪nor n f, pt n r h v⟫ = off n r h f := fun {f v} i => (V f v).2.1 i
  have lt : ∀ {f v}, ¬ inc n f v → ⟪nor n f, pt n r h v⟫ < off n r h f := fun {f v} i =>
    lt_of_le_of_ne (V f v).1 fun e => i ((V f v).2.2 e)
  have o1 : ∀ y, off n r h (.inr y) = b := fun _ => rfl
  have o2 : ∀ s, off n r h (.inl s) = h / 2 := fun _ => rfl
  -- the side whose plane is reached first
  obtain ⟨i, hi⟩ := Finite.exists_max fun i : ZMod n => ⟪nor n (.inr i), x⟫
  have a1 : ∀ j, inc n (.inr i) (j, i) := fun j => Or.inl rfl
  have a2 : ∀ j, inc n (.inr i) (j, i + 1) := fun j => Or.inr rfl
  have a3 : ∀ j, ¬ inc n (.inr (i + 1)) (j, i) := by
    rintro j (k | k)
    · exact ne_small hn (k := 1) (by omega) (by omega) (by omega) (by push_cast; linear_combination -k)
    · exact ne_small hn (k := 2) (by omega) (by omega) (by omega) (by push_cast; linear_combination -k)
  have a4 : ∀ j, inc n (.inr (i + 1)) (j, i + 1) := fun j => Or.inl rfl
  have a5 : ∀ j, ¬ inc n (.inr (i - 1)) (j, i + 1) := by
    rintro j (k | k)
    · exact ne_small hn (k := 2) (by omega) (by omega) (by omega) (by push_cast; linear_combination k)
    · exact ne_small hn (k := 1) (by omega) (by omega) (by omega) (by push_cast; linear_combination k)
  have a6 : ∀ j, inc n (.inr (i - 1)) (j, i) := fun j => Or.inr (by ring)
  -- choose the base on the side of x
  obtain ⟨j, hj⟩ : ∃ j : Fin 2, 0 ≤ ⟪nor n (.inl j), x⟫ := by
    rcases le_total 0 (x 2) with k | k
    · exact ⟨0, by rw [inn]; simp [nor, sg]; exact k⟩
    · exact ⟨1, by rw [inn]; simp [nor, sg]; exact k⟩
  have q1 : 0 < ⟪nor n (.inr i) - nor n (.inr (i + 1)), pt n r h (j, i)⟫ := by
    rw [inner_sub_left, eq (a1 j)]; linarith [lt (a3 j), o1 i, o1 (i + 1)]
  have q3 : 0 < ⟪nor n (.inr i) - nor n (.inr (i - 1)), pt n r h (j, i + 1)⟫ := by
    rw [inner_sub_left, eq (a2 j)]; linarith [lt (a5 j), o1 i, o1 (i - 1)]
  have q2 : 0 < ⟪(h / 2)⁻¹ • nor n (.inl j) - b⁻¹ • nor n (.inr i), cen h j⟫ := by
    rw [inner_sub_left, inner_smul_left, inner_smul_left, side_cen hn, base_cen hn, sg_sq]
    simp only [conj_trivial]
    rw [mul_zero, sub_zero, mul_one, inv_mul_cancel₀ h2.ne']; norm_num
  have ij : ∀ k, inc n (.inl j) (j, k) := fun k => rfl
  obtain ⟨α, β, γ, e, e1, e2, e3⟩ := lp (A := pt n r h (j, i)) (B := cen h j) (D := pt n r h (j, i + 1))
    q1 (by rw [inner_sub_left, side_cen hn, side_cen hn, sub_self]) (by rw [inner_sub_left, eq (a2 j), eq (a4 j), o1, o1, sub_self])
    q2 (by rw [inner_sub_left, inner_smul_left, inner_smul_left, eq (a1 j), eq (ij i), o1, o2]
           simp only [conj_trivial]
           rw [inv_mul_cancel₀ b0.ne', inv_mul_cancel₀ h2.ne', sub_self])
    (by rw [inner_sub_left, inner_smul_left, inner_smul_left, eq (a2 j), eq (ij _), o1, o2]
        simp only [conj_trivial]
        rw [inv_mul_cancel₀ b0.ne', inv_mul_cancel₀ h2.ne', sub_self])
    q3 (by rw [inner_sub_left, eq (a1 j), eq (a6 j), o1, o1, sub_self]) (by rw [inner_sub_left, side_cen hn, side_cen hn, sub_self]) x
  have p0 : 0 ≤ α := by
    refine coef (a := α) ?_ q1
    rw [← e1, inner_sub_left]; linarith [hi (i + 1)]
  have g0 : 0 ≤ γ := by
    refine coef (a := γ) ?_ q3
    rw [← e3, inner_sub_left]; linarith [hi (i - 1)]
  have s1 : α + γ ≤ 1 := by
    have := hx (.inr i)
    rw [e] at this
    simp only [inner_add_right, inner_smul_right, eq (a1 j), eq (a2 j), side_cen hn, o1] at this
    by_contra c'; push Not at c'
    have := mul_lt_mul_of_pos_right c' b0; linarith
  have s2 : α + β + γ ≤ 1 := by
    have := hx (.inl j)
    rw [e] at this
    simp only [inner_add_right, inner_smul_right, eq (ij i), eq (ij _), base_cen hn, sg_sq, o2] at this
    by_contra c'; push Not at c'
    have := mul_lt_mul_of_pos_right c' h2; linarith
  have s3 : 0 ≤ α + β + γ := by
    rw [e] at hj
    simp only [inner_add_right, inner_smul_right, eq (ij i), eq (ij _), base_cen hn, sg_sq, o2] at hj
    refine coef (k := h / 2) ?_ h2; linarith
  rcases le_total 0 β with b1 | b1
  · rw [e]; exact in_hull Kc z0 (mem _) (cm _) (mem _) p0 b1 g0 s2
  · -- the side is reached before the base: slide the two corners down their edges
    have m0 : 0 < α + γ ∨ α + γ = 0 := (by positivity : 0 ≤ α + γ).lt_or_eq.imp id Eq.symm
    rcases m0 with m0 | m0
    · obtain ⟨j', hj'⟩ : ∃ j', cen h j' = - cen h j := by
        have := fin2 j
        rcases this with rfl | rfl
        · exact ⟨1, by ext i; fin_cases i <;> simp [cen, sg]⟩
        · exact ⟨0, by ext i; fin_cases i <;> simp [cen, sg]⟩
      have low : ∀ k, pt n r h (j', k) = pt n r h (j, k) - (2:ℝ) • cen h j := by
        intro k
        have z := congrArg (fun y : E => y 2) hj'
        simp only [cen, PiLp.neg_apply] at z
        have z' : h / 2 * sg j' = -(h / 2 * sg j) := z
        ext i; fin_cases i
        · simp [pt, cen]
        · simp [pt, cen]
        · simp only [pt, cen, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          change h / 2 * sg j' = h / 2 * sg j - 2 * (h / 2 * sg j)
          rw [z']; ring
      set t := -β / (2 * (α + γ)) with ht
      have T0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
      have T1 : t ≤ 1 := by rw [ht, div_le_one (by linarith)]; linarith
      have edge : ∀ k, pt n r h (j, k) - (2 * t) • cen h j ∈ convexHull ℝ (range (pt n r h)) := by
        intro k
        have := Kc (mem (j, k)) (mem (j', k)) (a := 1 - t) (b := t) (by linarith) T0 (by ring)
        rw [low] at this
        convert this using 1; module
      have := in_hull Kc z0 (edge i) z0 (edge (i + 1)) p0 le_rfl g0 (by linarith)
      convert this using 1
      have tt : (α + γ) * (2 * t) = -β := by rw [ht]; field_simp
      have : β • cen h j = -((α + γ) * (2 * t)) • cen h j := by rw [tt, neg_neg]
      rw [e, this]; module
    · have p1 : α = 0 := by linarith
      have g1 : γ = 0 := by linarith
      have : β = 0 := by linarith
      rw [e, p1, g1, this]; simpa using z0

/-- The right prism of height h over a regular n-gon of circumradius r. -/
noncomputable def solid : Realization (inc n) where
  p := pt n r h
  a := nor n
  b := off n r h
  hull := by
    apply Subset.antisymm
    · refine convexHull_min ?_ ?_
      · rintro _ ⟨c, rfl⟩ f; exact (val hn hr hh f c).1
      · rw [setOf_forall]
        exact convex_iInter fun f => convex_halfSpace_le (innerₛₗ ℝ _).isLinear _
    · exact fun x hx => half_in_hull hn hr hh hx
  inside := ⟨0, fun f => by
    obtain ⟨t1, t2, t3⟩ := trig hn
    rw [inner_zero_right]
    rcases f with s | x
    · change 0 < h / 2; positivity
    · change 0 < r * (1 + Real.cos (2 * π / n)); positivity⟩
  facet f := by
    obtain ⟨t1, t2, t3⟩ := trig hn
    have V := val hn hr hh
    rcases f with s | c
    · refine ⟨cen h s, ?_, fun g hg => ?_⟩
      · rw [base_cen hn, sg_sq]; change h / 2 * 1 = h / 2; ring
      · rcases g with t | x
        · have : t ≠ s := fun e => hg (by rw [e])
          rw [base_cen hn]
          rcases sg_cases t s with ⟨e, -⟩ | ⟨-, e⟩
          · exact absurd e this
          · rw [e]; change h / 2 * -1 < h / 2; linarith
        · rw [side_cen hn]; change 0 < r * (1 + Real.cos (2 * π / n)); positivity
    · refine ⟨(1/4 : ℝ) • pt n r h (0, c) + (1/4 : ℝ) • pt n r h (1, c) + (1/4 : ℝ) • pt n r h (0, c + 1) +
          (1/4 : ℝ) • pt n r h (1, c + 1), ?_, fun g hg => ?_⟩
      · simp only [inner_add_right, inner_smul_right, (V (.inr c) (_, c)).2.1 (Or.inl rfl),
          (V (.inr c) (_, c + 1)).2.1 (Or.inr rfl)]; ring
      · simp only [inner_add_right, inner_smul_right]
        have some : ¬ (inc n g (0, c) ∧ inc n g (1, c) ∧ inc n g (0, c + 1)) := by
          rintro ⟨g1, g2, g3⟩
          rcases g with s | y
          · have g1 : (0 : Fin 2) = s := g1
            have g2 : (1 : Fin 2) = s := g2
            exact zero_ne_one (g1.trans g2.symm)
          · have g1 : c = y ∨ c = y + 1 := g1
            have g3 : c + 1 = y ∨ c + 1 = y + 1 := g3
            rcases g3 with k | k
            · rcases g1 with l | l
              · exact ne_small hn (k := 1) (by omega) (by omega) (by omega) (by push_cast; linear_combination k - l)
              · exact ne_small hn (k := 2) (by omega) (by omega) (by omega) (by push_cast; linear_combination k - l)
            · exact hg (by rw [add_right_cancel k])
        have l1 := (V g (0, c)).1; have l2 := (V g (1, c)).1; have l3 := (V g (0, c + 1)).1; have l4 := (V g (1, c + 1)).1
        have st : ∀ z, ¬ inc n g z → ⟪nor n g, pt n r h z⟫ < off n r h g := fun z k =>
          lt_of_le_of_ne (V g z).1 fun e => k ((V g z).2.2 e)
        by_cases a1 : inc n g (0, c)
        · by_cases a2 : inc n g (1, c)
          · have := st _ fun k => some ⟨a1, a2, k⟩; linarith
          · have := st _ a2; linarith
        · have := st _ a1; linarith
  vertex v := by
    obtain ⟨t1, t2, t3⟩ := trig hn
    obtain ⟨j, i⟩ := v
    have e : ∀ w : Fin 2 × ZMod n, ⟪(!₂[C i, S i, sg j] : E), pt n r h w⟫ = r * C (w.2 - i) + h / 2 * (sg j * sg w.1) := by
      intro w; rw [inn, (Ring.sub w.2 i).1]; simp [pt]; ring
    set m := max (r * Real.cos (2 * π / n) + h / 2) (r - h / 2) with hm
    have m1 : m < r + h / 2 := max_lt (by have := mul_lt_mul_of_pos_left t2 hr; linarith) (by linarith)
    refine ⟨!₂[C i, S i, sg j], (m + (r + h / 2)) / 2, ?_, ?_⟩
    · rw [e]; simp only [sub_self, Ring.zero.1, sg_sq]; linarith
    · rintro ⟨j', k⟩ hw
      rw [e]
      have : r * C (k - i) + h / 2 * (sg j * sg j') ≤ m := by
        have s1 : sg j * sg j' ≤ 1 := by rcases sg_cases j j' with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]; norm_num
        by_cases ki : k = i
        · subst ki
          have jj : j ≠ j' := by rintro rfl; exact hw rfl
          rcases sg_cases j j' with ⟨e, -⟩ | ⟨-, e⟩
          · exact absurd e jj
          · rw [e, sub_self, Ring.zero.1]; exact le_trans (by linarith) (le_max_right _ _)
        · have := mul_le_mul_of_nonneg_left (C_le hn (sub_ne_zero.2 ki)) hr.le
          have := mul_le_mul_of_nonneg_left s1 (by positivity : 0 ≤ h / 2)
          exact le_trans (by linarith) (le_max_left _ _)
      linarith
  inc_iff f v := (val hn hr hh f v).2
end Realize.Prism
