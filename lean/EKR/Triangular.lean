/-
  Corollary 8.10: a type with a triangular face is nonconformal, so some realization has no
  optimal star.
-/
import EKR.Realizations
set_option linter.all false
set_option linter.deprecated false

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace Realize
namespace Realization
variable {F V : Type} {inc : F → V → Prop} [Fintype F] [DecidableEq F] [Finite V]
variable (R : Realization inc)

include R in
/-- Across the side xy of a triangular face xyz there is another face. -/
theorem across {T : F} {x y z : V} (hT : ∀ v, inc T v ↔ v = x ∨ v = y ∨ v = z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) : ∃ f, f ≠ T ∧ inc f x ∧ inc f y := by
  by_contra no
  push Not at no
  have Tx : inc T x := (hT x).2 (Or.inl rfl)
  have Ty : inc T y := (hT y).2 (Or.inr (Or.inl rfl))
  have Tz : inc T z := (hT z).2 (Or.inr (Or.inr rfl))
  set m : E := (2:ℝ)⁻¹ • (R.p x + R.p y) with hm
  set e : E := R.p y - R.p x with he
  have em : ∀ a : E, ⟪a, m⟫ = (⟪a, R.p x⟫ + ⟪a, R.p y⟫) / 2 := fun a => by
    rw [hm, inner_smul_right, inner_add_right]; ring
  -- the part of m - z perpendicular to the side
  set t : ℝ := ⟪e, m - R.p z⟫ / ⟪e, e⟫ with ht
  set n : E := (m - R.p z) - t • e with hn
  have e0 : e ≠ 0 := fun h => by
    obtain ⟨u, s, h1, h2⟩ := R.vertex x
    have := h2 y (Ne.symm xy)
    have k : R.p y = R.p x := sub_eq_zero.1 h
    rw [k] at this; linarith
  have ee : ⟪e, e⟫ ≠ 0 := inner_self_ne_zero.2 e0
  have ne : ⟪n, e⟫ = 0 := by
    rw [hn, inner_sub_left, inner_smul_left, real_inner_comm, ht]
    simp only [conj_trivial]; field_simp; ring
  have n0 : n ≠ 0 := by
    intro h
    have k : ((2:ℝ)⁻¹ - t) • (R.p y - R.p x) + (-1:ℝ) • (R.p z - R.p x) = 0 := by
      rw [← h, hn, hm, he]; module
    have := (R.not_collinear xy xz yz k).2
    norm_num at this
  have npos : 0 < ⟪n, n⟫ := real_inner_self_pos.2 n0
  have nz : ⟪n, m - R.p z⟫ = ⟪n, n⟫ := by
    have : m - R.p z = n + t • e := by rw [hn]; abel
    conv_lhs => rw [this]
    rw [inner_add_right, inner_smul_right, ne]; ring
  have nxy : ⟪n, R.p y⟫ = ⟪n, R.p x⟫ := by rw [he, inner_sub_right] at ne; linarith
  have nm : ⟪n, m⟫ = ⟪n, R.p x⟫ := by rw [em, nxy]; ring
  -- a small step from m away from z stays in the solid
  have lt : ∀ k, k ≠ T → ⟪R.a k, m⟫ < R.b k := fun k hk => by
    rw [em]
    have h1 := R.le_b k x; have h2 := R.le_b k y
    by_cases c : inc k x
    · have := R.lt_b (no k hk c); linarith
    · have := R.lt_b c; linarith
  have ev : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ k, k ≠ T → ⟪R.a k, m + s • (m - R.p z)⟫ < R.b k := by
    rw [eventually_all]; intro k
    by_cases h : k = T
    · exact Eventually.of_forall fun _ c => absurd h c
    · have c : Continuous fun s : ℝ => ⟪R.a k, m + s • (m - R.p z)⟫ := by fun_prop
      have := (c.tendsto 0).eventually (eventually_lt_nhds (b := R.b k) (by simpa using lt k h))
      exact (this.filter_mono nhdsWithin_le_nhds).mono fun s hs _ => hs
  obtain ⟨s, hs, s0⟩ := (ev.and self_mem_nhdsWithin).exists
  have s0 : 0 < s := s0
  have onT : ⟪R.a T, m + s • (m - R.p z)⟫ = R.b T := by
    rw [inner_add_right, em, inner_smul_right, inner_sub_right, em, R.eq_b Tx, R.eq_b Ty, R.eq_b Tz]; ring
  have mem : m + s • (m - R.p z) ∈ R.face T := by
    rw [R.mem_face]
    refine ⟨fun k => ?_, onT⟩
    by_cases h : k = T
    · rw [h, onT]
    · exact (hs k h).le
  have val : ⟪n, m + s • (m - R.p z)⟫ = ⟪n, R.p x⟫ + s * ⟪n, n⟫ := by
    rw [inner_add_right, nm, inner_smul_right, nz]
  have sn := mul_pos s0 npos
  have := R.face_lt (f := T) (c := n) (h := ⟪n, R.p x⟫ + s * ⟪n, n⟫) (fun w hw => by
    rcases (hT w).1 hw with rfl | rfl | rfl
    · linarith
    · linarith
    · rw [inner_sub_right, nm] at nz; linarith) mem
  linarith

include R in
/-- **Corollary 8.10**, first part: a type with a triangular face is nonconformal. -/
theorem triangle_nonconformal {T : F} {x y z : V} (hT : ∀ v, inc T v ↔ v = x ∨ v = y ∨ v = z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) : ¬ Conformal inc := by
  classical
  obtain ⟨C, CT, Cx, Cy⟩ := R.across hT xy xz yz
  obtain ⟨B, BT, Bx, Bz⟩ := R.across (T := T) (x := x) (y := z) (z := y) (fun v => by rw [hT]; tauto) xz xy yz.symm
  obtain ⟨A, AT, Ay, Az⟩ := R.across (T := T) (x := y) (y := z) (z := x) (fun v => by rw [hT]; tauto) yz xy.symm xz.symm
  have Tx : inc T x := (hT x).2 (Or.inl rfl)
  have Ty : inc T y := (hT y).2 (Or.inr (Or.inl rfl))
  have Tz : inc T z := (hT z).2 (Or.inr (Or.inr rfl))
  have not3 : ∀ f, f ≠ T → inc f x → inc f y → inc f z → False := fun f hf h1 h2 h3 => by
    have := R.share_two hf {x, y, z} (by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact ⟨h1, Tx⟩
      · exact ⟨h2, Ty⟩
      · exact ⟨h3, Tz⟩)
    rw [Finset.card_eq_three.2 ⟨x, y, z, xy, xz, yz, rfl⟩] at this; omega
  intro h
  obtain ⟨v, hv⟩ := h {T, A, B, C} (by
    intro f hf g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf hg
    rcases hf with rfl | rfl | rfl | rfl <;> rcases hg with rfl | rfl | rfl | rfl <;>
      first | exact ⟨x, by assumption, by assumption⟩ | exact ⟨y, by assumption, by assumption⟩ |
        exact ⟨z, by assumption, by assumption⟩)
  have vT := hv T (by simp)
  have vA := hv A (by simp)
  have vB := hv B (by simp)
  have vC := hv C (by simp)
  rcases (hT v).1 vT with rfl | rfl | rfl
  · exact not3 A AT vA Ay Az
  · exact not3 B BT Bx vB Bz
  · exact not3 C CT Cx Cy vC

include R in
/-- **Corollary 8.10.** If a type has a triangular face, some realization has no optimal star. -/
theorem triangle_no_star [∀ f v, Decidable (inc f v)] {T : F} {x y z : V}
    (hT : ∀ v, inc T v ↔ v = x ∨ v = y ∨ v = z) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ∃ R' : Realization inc, ∀ v, ¬ Optimal inc R'.weight (star inc v) :=
  R.part_two.2 (R.triangle_nonconformal hT xy xz yz)
end Realization
end Realize
