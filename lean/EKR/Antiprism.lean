/-
  Appendix A and Corollary 5.5.
-/
import EKR.SolidAngle
import EKR.AntiprismFamilies
set_option linter.all false
set_option linter.deprecated false

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Real
namespace Realize

/-! ### Points on a circle, indexed around a ring -/
namespace Ring
variable {N : ℕ} [NeZero N]
/-- cosine and sine of the angle 2πc/N -/
noncomputable def C (c : ZMod N) : ℝ := (ZMod.toCircle c : ℂ).re
noncomputable def S (c : ZMod N) : ℝ := (ZMod.toCircle c : ℂ).im

theorem int (k : ℤ) : C ((k : ℤ) : ZMod N) = Real.cos (2 * π * k / N) ∧ S ((k : ℤ) : ZMod N) = Real.sin (2 * π * k / N) := by
  have : (ZMod.toCircle ((k : ℤ) : ZMod N) : ℂ) = Complex.exp ((2 * π * k / N : ℝ) * Complex.I) := by
    rw [ZMod.toCircle_intCast]; congr 1; push_cast; ring
  rw [C, S, this, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; exact ⟨rfl, rfl⟩

theorem add (x y : ZMod N) : C (x + y) = C x * C y - S x * S y ∧ S (x + y) = S x * C y + C x * S y := by
  have : (ZMod.toCircle (x + y) : ℂ) = (ZMod.toCircle x : ℂ) * (ZMod.toCircle y : ℂ) := by
    rw [AddChar.map_add_eq_mul]; rfl
  constructor
  · simp only [C, S, this, Complex.mul_re]
  · simp only [C, S, this, Complex.mul_im]; ring

theorem sq (x : ZMod N) : C x ^ 2 + S x ^ 2 = 1 := by
  have := Circle.normSq_coe (ZMod.toCircle x)
  rw [Complex.normSq_apply] at this
  simp only [C, S]; linarith

theorem zero : C (0 : ZMod N) = 1 ∧ S (0 : ZMod N) = 0 := by
  have := int (N := N) 0; simpa using this

theorem neg (x : ZMod N) : C (-x) = C x ∧ S (-x) = - S x := by
  obtain ⟨h1, h2⟩ := add x (-x)
  rw [add_neg_cancel, zero.1] at h1
  rw [add_neg_cancel, zero.2] at h2
  have h := sq x
  constructor
  · linear_combination (-C (-x)) * h - C x * h1 - S x * h2
  · linear_combination (-S (-x)) * h + S x * h1 - C x * h2

theorem sub (x y : ZMod N) : C (x - y) = C x * C y + S x * S y ∧ S (x - y) = S x * C y - C x * S y := by
  rw [sub_eq_add_neg, (add x (-y)).1, (add x (-y)).2, (neg y).1, (neg y).2]; constructor <;> ring

/-- every index is an integer between 0 and N - 1 -/
theorem rep (x : ZMod N) : ∃ k : ℤ, 0 ≤ k ∧ k < N ∧ x = ((k : ℤ) : ZMod N) := by
  refine ⟨x.val, by positivity, by exact_mod_cast x.val_lt, by simp⟩

/-- the cosine is largest near 0: only c = 0 beats c = ±1 -/
theorem cos_lt {c : ZMod N} (h0 : c ≠ 0) (h1 : c ≠ 1) (h2 : c ≠ -1) : C c < Real.cos (2 * π / N) := by
  obtain ⟨k, k0, k1, rfl⟩ := rep c
  have N0 : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have a0 : k ≠ 0 := by rintro rfl; simp at h0
  have a1 : k ≠ 1 := by rintro rfl; simp at h1
  have a2 : k ≠ N - 1 := by rintro rfl; simp at h2
  have b1 : (2:ℝ) ≤ k := by exact_mod_cast (by omega : (2:ℤ) ≤ k)
  have b2 : (k:ℝ) ≤ N - 2 := by exact_mod_cast (by omega : k ≤ (N:ℤ) - 2)
  have pp := Real.pi_pos
  rw [(int k).1]
  rcases le_total (k:ℝ) (N / 2) with h | h
  · apply Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
    · rw [div_le_iff₀ N0]; nlinarith
    · rw [div_lt_div_iff_of_pos_right N0]; nlinarith
  · have : Real.cos (2 * π * k / N) = Real.cos (2 * π * (N - k) / N) := by
      rw [show 2 * π * (N - k) / N = 2 * π - 2 * π * k / N by field_simp, Real.cos_two_pi_sub]
    rw [this]
    apply Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
    · rw [div_le_iff₀ N0]; nlinarith
    · rw [div_lt_div_iff_of_pos_right N0]; nlinarith

theorem one : C (1 : ZMod N) = Real.cos (2 * π / N) ∧ S (1 : ZMod N) = Real.sin (2 * π / N) := by
  have := int (N := N) 1; simpa using this
end Ring

/-! ### The antiprism -/
theorem Realization.symm_perm {F V : Type} {inc : F → V → Prop} (R : Realization inc) (L : E ≃ₗᵢ[ℝ] E)
    (τ : V ≃ V) (h : ∀ v, L (R.p v) = R.p (τ v)) {f g : F} (hn : ∀ x, ⟪R.a g, L x⟫ = ⟪R.a f, x⟫)
    (hb : R.b g = R.b f) : L R.centroid = R.centroid ∧ R.weight f = R.weight g := by
  have b : L '' R.body = R.body := by
    have := L.toLinearEquiv.toLinearMap.image_convexHull (range R.p)
    have r : L '' range R.p = range R.p := by
      rw [← range_comp]
      ext x; constructor
      · rintro ⟨v, rfl⟩; exact ⟨τ v, (h v).symm⟩
      · rintro ⟨v, rfl⟩; exact ⟨τ.symm v, by rw [Function.comp, h, τ.apply_symm_apply]⟩
    change L '' (convexHull ℝ (range R.p)) = convexHull ℝ (range R.p)
    nth_rw 2 [← r]
    exact this
  refine R.symm_weight L b ?_
  ext y
  constructor
  · rintro ⟨x, ⟨x1, x2⟩, rfl⟩
    exact ⟨by rw [← b]; exact ⟨x, x1, rfl⟩, by rw [hn, hb, x2]⟩
  · rintro ⟨y1, y2⟩
    rw [← b] at y1
    obtain ⟨x, x1, rfl⟩ := y1
    exact ⟨x, ⟨x1, by rw [← hn, ← hb, y2]⟩, rfl⟩

/-- rotation about the third axis, with a reflection when e = -1 -/
noncomputable def rot (c s e : ℝ) (h : c ^ 2 + s ^ 2 = 1) (he : e ^ 2 = 1) : E ≃ₗᵢ[ℝ] E :=
  LinearIsometry.toLinearIsometryEquiv
    { toFun := fun x => !₂[c * x 0 - s * x 1, s * x 0 + c * x 1, e * x 2]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun a x => by ext i; fin_cases i <;> simp <;> ring
      norm_map' := fun x => by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_three, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs]
        change (c * x 0 - s * x 1) ^ 2 + (s * x 0 + c * x 1) ^ 2 + (e * x 2) ^ 2 = _
        linear_combination (x 0 ^ 2 + x 1 ^ 2) * h + x 2 ^ 2 * he } rfl
theorem rot_apply (c s e : ℝ) (h : c ^ 2 + s ^ 2 = 1) (he : e ^ 2 = 1) (x : E) :
    rot c s e h he x = !₂[c * x 0 - s * x 1, s * x 0 + c * x 1, e * x 2] := rfl

/-- signs of three functionals decide a cone -/
theorem lp {A B D l₁ l₂ l₃ : E} (h1 : 0 < ⟪l₁, A⟫) (h1b : ⟪l₁, B⟫ = 0) (h1d : ⟪l₁, D⟫ = 0)
    (h2 : 0 < ⟪l₂, B⟫) (h2a : ⟪l₂, A⟫ = 0) (h2d : ⟪l₂, D⟫ = 0) (h3 : 0 < ⟪l₃, D⟫) (h3a : ⟪l₃, A⟫ = 0)
    (h3b : ⟪l₃, B⟫ = 0) (x : E) : ∃ α β γ : ℝ, x = α • A + β • B + γ • D ∧
      ⟪l₁, x⟫ = α * ⟪l₁, A⟫ ∧ ⟪l₂, x⟫ = β * ⟪l₂, B⟫ ∧ ⟪l₃, x⟫ = γ * ⟪l₃, D⟫ := by
  have e : ∀ α β γ : ℝ, ⟪l₁, α • A + β • B + γ • D⟫ = α * ⟪l₁, A⟫ ∧ ⟪l₂, α • A + β • B + γ • D⟫ = β * ⟪l₂, B⟫ ∧
      ⟪l₃, α • A + β • B + γ • D⟫ = γ * ⟪l₃, D⟫ := by
    intro α β γ
    simp only [inner_add_right, inner_smul_right, h1b, h1d, h2a, h2d, h3a, h3b]
    refine ⟨by ring, by ring, by ring⟩
  obtain ⟨α, β, γ, h⟩ := span3 (e₁ := A) (e₂ := B) (e₃ := D) (fun α β γ h => by
    obtain ⟨a, b, c⟩ := e α β γ
    rw [h, inner_zero_right] at a b c
    exact ⟨(mul_eq_zero.1 a.symm).resolve_right h1.ne', (mul_eq_zero.1 b.symm).resolve_right h2.ne',
      (mul_eq_zero.1 c.symm).resolve_right h3.ne'⟩) x
  exact ⟨α, β, γ, h, by rw [h]; exact e α β γ⟩

theorem in_hull {K : Set E} (hK : Convex ℝ K) (h0 : (0:E) ∈ K) {A B D : E} (hA : A ∈ K) (hB : B ∈ K) (hD : D ∈ K)
    {α β γ : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β) (hc : 0 ≤ γ) (h : α + β + γ ≤ 1) : α • A + β • B + γ • D ∈ K := by
  have e : α • A + β • B + γ • D = ∑ i : Fin 4, (![α, β, γ, 1 - α - β - γ] i) • ((![A, B, D, 0] : Fin 4 → E) i) := by
    rw [Fin.sum_univ_four]; simp
  rw [e]
  refine hK.sum_mem (fun i _ => ?_) ?_ fun i _ => ?_
  · fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · change 0 ≤ 1 - α - β - γ; linarith
  · rw [Fin.sum_univ_four]; simp
  · fin_cases i <;> assumption

theorem coef {a k : ℝ} (h : 0 ≤ a * k) (hk : 0 < k) : 0 ≤ a := by
  by_contra c; push Not at c
  have := mul_neg_of_neg_of_pos c hk; linarith

namespace Anti
open Ring Antiprisms
variable {n : ℕ} [NeZero n]

/-- +1 on the top base (parity 0) and -1 on the bottom base -/
def sg (s : ZMod 2) : ℝ := if s = 0 then 1 else -1
def par (c : ZMod (2 * n)) : ZMod 2 := ZMod.castHom (Dvd.intro n rfl) (ZMod 2) c

omit [NeZero n] in
theorem par_add (c d : ZMod (2 * n)) : par (c + d) = par c + par d := map_add _ _ _
omit [NeZero n] in
theorem par_one : par (1 : ZMod (2 * n)) = 1 := map_one _
omit [NeZero n] in
theorem par_sub (c d : ZMod (2 * n)) : par (c - d) = par c - par d := map_sub _ _ _
theorem p2a : ∀ s : ZMod 2, s + 1 + 1 = s := by decide
theorem p2b : ∀ s : ZMod 2, s - 1 - 1 = s := by decide
theorem p2c : ∀ s : ZMod 2, s - 1 = s → False := by decide
theorem two (s : ZMod 2) : s = 0 ∨ s = 1 := by revert s; decide
theorem sg_sq (s : ZMod 2) : sg s * sg s = 1 := by unfold sg; split_ifs <;> norm_num
theorem sg_flip (s : ZMod 2) : sg (s + 1) = - sg s ∧ sg (s - 1) = - sg s := by
  rcases two s with rfl | rfl <;> simp [sg] <;> decide
theorem sg_cases (s t : ZMod 2) : (s = t ∧ sg s * sg t = 1) ∨ (s ≠ t ∧ sg s * sg t = -1) := by
  rcases two s with rfl | rfl <;> rcases two t with rfl | rfl <;> simp [sg]

/-- vertex c at the angle cπ/n, at height h/2 or -h/2 -/
noncomputable def pt (n : ℕ) [NeZero n] (r h : ℝ) (c : ZMod (2 * n)) : E := !₂[r * C c, r * S c, h / 2 * sg (par c)]
noncomputable def kap (n : ℕ) (r h : ℝ) : ℝ := r * (1 - Real.cos (π / n)) / h
noncomputable def nor (n : ℕ) [NeZero n] (r h : ℝ) : ZMod 2 ⊕ ZMod (2 * n) → E
  | .inl s => !₂[0, 0, sg s]
  | .inr x => !₂[C x, S x, - sg (par x) * kap n r h]
noncomputable def off (n : ℕ) (r h : ℝ) : ZMod 2 ⊕ ZMod (2 * n) → ℝ
  | .inl _ => h / 2
  | .inr _ => r * (1 + Real.cos (π / n)) / 2

theorem c1 : C (1 : ZMod (2 * n)) = Real.cos (π / n) ∧ S (1 : ZMod (2 * n)) = Real.sin (π / n) := by
  have := one (N := 2 * n)
  rwa [show 2 * π / ((2 * n : ℕ) : ℝ) = π / n by push_cast; field_simp] at this

section
variable {r h : ℝ} (hn : 3 ≤ n) (hr : 0 < r) (hh : 0 < h)
include hn

theorem cos_pos' : 1 / 2 ≤ Real.cos (π / n) ∧ Real.cos (π / n) < 1 ∧ 0 < Real.sin (π / n) := by
  have n0 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have pp := Real.pi_pos
  have t0 : 0 < π / n := by positivity
  have t1 : π / n ≤ π / 3 := div_le_div_of_nonneg_left pp.le (by norm_num) n0
  refine ⟨?_, ?_, Real.sin_pos_of_pos_of_lt_pi t0 (by linarith)⟩
  · rw [← Real.cos_pi_div_three]; exact Real.cos_le_cos_of_nonneg_of_le_pi t0.le (by linarith) t1
  · rw [← Real.cos_zero]; exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) t0

omit hn in
theorem base_val (s : ZMod 2) (c : ZMod (2 * n)) : ⟪nor n r h (.inl s), pt n r h c⟫ = h / 2 * (sg s * sg (par c)) := by
  rw [inn]; simp [nor, pt]; ring

omit hn in
include hh in
theorem side_val (x c : ZMod (2 * n)) : ⟪nor n r h (.inr x), pt n r h c⟫ =
    r * C (c - x) - r * (1 - Real.cos (π / n)) / 2 * (sg (par x) * sg (par c)) := by
  rw [inn, (Ring.sub c x).1]; simp [nor, pt, kap]; field_simp; ring

include hr hh in
/-- each half-space contains all vertices, with equality exactly on its face -/
theorem val (f : ZMod 2 ⊕ ZMod (2 * n)) (c : ZMod (2 * n)) :
    ⟪nor n r h f, pt n r h c⟫ ≤ off n r h f ∧ (inc n f c ↔ ⟪nor n r h f, pt n r h c⟫ = off n r h f) := by
  obtain ⟨k1, k2, -⟩ := cos_pos' hn
  rcases f with s | x
  · rw [base_val]
    change _ ≤ h / 2 ∧ (par c = s ↔ _ = h / 2)
    rcases sg_cases s (par c) with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e']
    · exact ⟨by linarith, fun _ => by ring, fun _ => e.symm⟩
    · exact ⟨by linarith, fun k => absurd k.symm e, fun k => by linarith⟩
  · rw [side_val hh]
    change _ ≤ r * (1 + Real.cos (π / n)) / 2 ∧ ((c = x - 1 ∨ c = x ∨ c = x + 1) ↔ _ = r * (1 + Real.cos (π / n)) / 2)
    have sub_par : par (c - x) = par c - par x := par_sub c x
    have h1 : c - x = 1 ↔ c = x + 1 := by rw [sub_eq_iff_eq_add']
    have h2 : c - x = -1 ↔ c = x - 1 := by rw [sub_eq_iff_eq_add', sub_eq_add_neg]
    have h0 : c - x = 0 ↔ c = x := sub_eq_zero
    have par1 : par (1 : ZMod (2 * n)) = 1 := par_one
    have parm : par (-1 : ZMod (2 * n)) = 1 := by
      have := par_sub (0 : ZMod (2 * n)) 1
      rw [zero_sub, par1] at this; rw [this]; have : par (0 : ZMod (2 * n)) = 0 := map_zero _; rw [this]; decide
    rcases sg_cases (par x) (par c) with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e']
    · -- same parity
      have p0 : par (c - x) = 0 := by rw [sub_par, e, sub_self]
      have n1 : c - x ≠ 1 := fun k => by rw [k, par1] at p0; exact absurd p0 (by decide)
      have n2 : c - x ≠ -1 := fun k => by rw [k, parm] at p0; exact absurd p0 (by decide)
      by_cases z : c - x = 0
      · rw [z, Ring.zero.1]
        exact ⟨by linarith, fun _ => by ring, fun _ => Or.inr (Or.inl (h0.1 z))⟩
      · have lt := cos_lt z n1 n2
        rw [show 2 * π / ((2 * n : ℕ) : ℝ) = π / n by push_cast; field_simp] at lt
        have := mul_lt_mul_of_pos_left lt hr
        have := mul_lt_mul_of_pos_left k2 hr
        refine ⟨by linarith, fun k => ?_, fun k => by linarith⟩
        rcases k with k | k | k
        · exact absurd (h2.2 k) n2
        · exact absurd (h0.2 k) z
        · exact absurd (h1.2 k) n1
    · have p0 : par (c - x) ≠ 0 := by rw [sub_par, sub_ne_zero]; exact Ne.symm e
      have z : c - x ≠ 0 := fun k => p0 (by rw [k]; exact map_zero _)
      by_cases a : c - x = 1
      · rw [a, c1.1]
        exact ⟨by linarith, fun _ => by ring, fun _ => Or.inr (Or.inr (h1.1 a))⟩
      by_cases b : c - x = -1
      · rw [b, (Ring.neg _).1, c1.1]
        exact ⟨by linarith, fun _ => by ring, fun _ => Or.inl (h2.1 b)⟩
      have lt := cos_lt z a b
      rw [show 2 * π / ((2 * n : ℕ) : ℝ) = π / n by push_cast; field_simp] at lt
      have := mul_lt_mul_of_pos_left lt hr
      refine ⟨by linarith, fun k => ?_, fun k => by linarith⟩
      rcases k with k | k | k
      · exact absurd (h2.2 k) b
      · exact absurd (h0.2 k) z
      · exact absurd (h1.2 k) a

/-- centre of a base -/
noncomputable def cen (h : ℝ) (s : ZMod 2) : E := !₂[0, 0, h / 2 * sg s]

omit hn in
theorem nor_cen (f : ZMod 2 ⊕ ZMod (2 * n)) (s : ZMod 2) (hh : 0 < h) : ⟪nor n r h f, cen h s⟫ =
    match f with
    | .inl t => h / 2 * (sg t * sg s)
    | .inr x => - (r * (1 - Real.cos (π / n)) / 2 * (sg (par x) * sg s)) := by
  rcases f with t | x
  · rw [inn]; simp [nor, cen]; ring
  · rw [inn]; simp [nor, cen, kap]; field_simp

/-- the centre of a base is the mean of its vertices -/
theorem cen_mem (s : ZMod 2) : cen h s ∈ convexHull ℝ (range (pt n r h)) := by
  classical
  obtain ⟨k1, k2, k3⟩ := cos_pos' hn
  set T := Finset.univ.filter fun c : ZMod (2 * n) => par c = s with hT
  have ne : T.Nonempty := by
    obtain ⟨v, hv⟩ := even_exists (n := n) s
    exact ⟨v, by simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]; exact hv⟩
  have T0 : (0:ℝ) < T.card := by exact_mod_cast Finset.card_pos.2 ne
  have shift : ∀ g : ZMod (2 * n) → ℝ, ∑ c ∈ T, g (c + 2) = ∑ c ∈ T, g c := by
    intro g
    refine Finset.sum_bij' (fun c _ => c + 2) (fun c _ => c - 2) ?_ ?_ (fun c _ => by ring) (fun c _ => by ring) (fun c _ => rfl)
    · intro c hc
      simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      rw [show c + 2 = c + 1 + 1 by ring, par_add, par_add, par_one, hc]; exact p2a s
    · intro c hc
      simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      rw [show c - 2 = c - 1 - 1 by ring, par_sub, par_sub, par_one, hc]; exact p2b s
  have C2 : C (2 : ZMod (2 * n)) = 2 * Real.cos (π / n) ^ 2 - 1 ∧ S (2 : ZMod (2 * n)) = 2 * Real.sin (π / n) * Real.cos (π / n) := by
    obtain ⟨a, b⟩ := Ring.add (1 : ZMod (2 * n)) 1
    rw [one_add_one_eq_two, c1.1, c1.2] at a b
    have := Real.sin_sq_add_cos_sq (π / n)
    exact ⟨by rw [a]; linear_combination -this, by rw [b]; ring⟩
  have e1 := shift C
  have e2 := shift S
  simp only [fun c : ZMod (2 * n) => (Ring.add c 2).1, fun c : ZMod (2 * n) => (Ring.add c 2).2, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.sum_mul, C2.1, C2.2] at e1 e2
  set X := ∑ c ∈ T, C c
  set Y := ∑ c ∈ T, S c
  have cs := Real.sin_sq_add_cos_sq (π / n)
  have q : X = 0 ∧ Y = 0 := by
    have d1 : Real.sin (π / n) * X + Real.cos (π / n) * Y = 0 := by
      have : 2 * Real.sin (π / n) * (Real.sin (π / n) * X + Real.cos (π / n) * Y) = 0 := by
        linear_combination -e1 + 2 * X * cs
      exact (mul_eq_zero.1 this).resolve_left (by positivity)
    have d2 : Real.cos (π / n) * X - Real.sin (π / n) * Y = 0 := by
      have : 2 * Real.sin (π / n) * (Real.cos (π / n) * X - Real.sin (π / n) * Y) = 0 := by
        linear_combination e2 - 2 * Y * cs
      exact (mul_eq_zero.1 this).resolve_left (by positivity)
    exact ⟨by linear_combination Real.sin (π / n) * d1 + Real.cos (π / n) * d2 - X * cs,
      by linear_combination Real.cos (π / n) * d1 - Real.sin (π / n) * d2 - Y * cs⟩
  have : cen h s = ∑ c ∈ T, (T.card : ℝ)⁻¹ • pt n r h c := by
    have ap : ∀ i : Fin 3, (∑ c ∈ T, (T.card : ℝ)⁻¹ • pt n r h c) i = (T.card : ℝ)⁻¹ * ∑ c ∈ T, pt n r h c i := by
      intro i
      have := map_sum (EuclideanSpace.proj (𝕜 := ℝ) i) (fun c => (T.card : ℝ)⁻¹ • pt n r h c) T
      simp only [PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum] at this
      exact this
    ext i
    rw [ap]
    fin_cases i
    · have : ∑ c ∈ T, pt n r h c 0 = r * X := by rw [Finset.mul_sum]; rfl
      simp only [Fin.zero_eta, this, q.1]; simp [cen]
    · have : ∑ c ∈ T, pt n r h c 1 = r * Y := by rw [Finset.mul_sum]; rfl
      simp only [Fin.mk_one, this, q.2]; simp [cen]
    · have : ∑ c ∈ T, pt n r h c 2 = T.card * (h / 2 * sg s) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun c hc => ?_
        simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hc
        rw [← hc]; rfl
      simp only [Fin.reduceFinMk, this]
      rw [inv_mul_cancel_left₀ T0.ne']; rfl
  rw [this]
  exact (convex_convexHull _ _).sum_mem (fun _ _ => by positivity) (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ T0.ne'])
    fun c _ => subset_convexHull _ _ ⟨c, rfl⟩

omit [NeZero n] in
/-- small integers are different around the ring -/
theorem ne_small {k : ℤ} (h1 : -5 ≤ k) (h2 : k ≤ 5) (h0 : k ≠ 0) : (k : ZMod (2 * n)) ≠ 0 := fun e => by
  have := small hn (by omega) (by omega) e; omega

include hr hh in
/-- **Appendix A**: the n-antiprism, with exactly the faces listed in Section 5. -/
theorem half_in_hull {x : E} (hx : ∀ f, ⟪nor n r h f, x⟫ ≤ off n r h f) : x ∈ convexHull ℝ (range (pt n r h)) := by
  obtain ⟨k1, k2, k3⟩ := cos_pos' hn
  have Kc := convex_convexHull ℝ (range (pt n r h))
  have mem : ∀ c, pt n r h c ∈ convexHull ℝ (range (pt n r h)) := fun c => subset_convexHull _ _ ⟨c, rfl⟩
  have cm := cen_mem (r := r) (h := h) hn
  have z0 : (0:E) ∈ convexHull ℝ (range (pt n r h)) := by
    have := Kc (cm 0) (cm 1) (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
    convert this using 1
    ext i; fin_cases i <;> simp [cen, sg]
  set b := r * (1 + Real.cos (π / n)) / 2 with hb
  have b0 : 0 < b := by positivity
  have V := val hn hr hh
  have eq : ∀ {f c}, inc n f c → ⟪nor n r h f, pt n r h c⟫ = off n r h f := fun {f c} i => (V f c).2.1 i
  have lt : ∀ {f c}, ¬ inc n f c → ⟪nor n r h f, pt n r h c⟫ < off n r h f := fun {f c} i =>
    lt_of_le_of_ne (V f c).1 fun e => i ((V f c).2.2 e)
  have o1 : ∀ y, off n r h (.inr y) = b := fun _ => rfl
  have o2 : ∀ s, off n r h (.inl s) = h / 2 := fun _ => rfl
  have flip : ∀ c : ZMod (2 * n), par (c + 1) = par c + 1 ∧ par (c - 1) = par c + 1 := fun c => by
    rw [par_add, par_sub, par_one]; refine ⟨rfl, ?_⟩; generalize par c = s; revert s; decide
  obtain ⟨f, hf⟩ := Finite.exists_max fun f => ⟪nor n r h f, x⟫ / off n r h f
  rcases f with s | c
  · -- the largest value is on a base
    obtain ⟨⟨c, hc⟩, hcm⟩ := @Finite.exists_max {c : ZMod (2 * n) // par c = s + 1} ℝ _
      (by obtain ⟨v, hv⟩ := even_exists (n := n) (s + 1); exact ⟨⟨v, hv⟩⟩) _ fun c => C c.1 * x 0 + S c.1 * x 1
    simp only [Subtype.forall] at hcm
    have s1 : par (c - 1) = s := by rw [(flip c).2, hc]; exact p2a s
    have s2 : par (c + 1) = s := by rw [(flip c).1, hc]; exact p2a s
    have p2 : par (c + 2) = s + 1 := by rw [show c + 2 = c + 1 + 1 by ring, (flip _).1, s2]
    have p3 : par (c - 2) = s + 1 := by rw [show c - 2 = c - 1 - 1 by ring, (flip _).2, s1]
    have ho : ∀ y z : ZMod (2 * n), ⟪(!₂[C c - C y, S c - S y, 0] : E), pt n r h z⟫ = r * (C (z - c) - C (z - y)) := by
      intro y z; rw [inn, (Ring.sub z c).1, (Ring.sub z y).1]; simp [pt]; ring
    have ho' : ∀ y : ZMod (2 * n), ⟪(!₂[C c - C y, S c - S y, 0] : E), cen h s⟫ = 0 := by
      intro y; rw [inn]; simp [cen]
    have c3 : C (3 : ZMod (2 * n)) < Real.cos (π / n) := by
      have := cos_lt (c := (3 : ZMod (2 * n))) (by simpa using ne_small hn (k := 3) (by omega) (by omega) (by omega))
        (by have := ne_small hn (k := 2) (by omega) (by omega) (by omega)
            intro e; apply this; push_cast; linear_combination e)
        (by have := ne_small hn (k := 4) (by omega) (by omega) (by omega)
            intro e; apply this; push_cast; linear_combination e)
      rwa [show 2 * π / ((2 * n : ℕ) : ℝ) = π / n by push_cast; field_simp] at this
    have cm1 : C (-1 : ZMod (2 * n)) = Real.cos (π / n) := by rw [(Ring.neg _).1, c1.1]
    have cm3 : C (-3 : ZMod (2 * n)) = C (3 : ZMod (2 * n)) := (Ring.neg _).1
    have i1 : inc n (.inl s) (c - 1) := s1
    have i2 : inc n (.inl s) (c + 1) := s2
    have j1 : inc n (.inr c) (c - 1) := Or.inl rfl
    have j2 : inc n (.inr c) (c + 1) := Or.inr (Or.inr rfl)
    have cs : ⟪nor n r h (.inr c), cen h s⟫ = r * (1 - Real.cos (π / n)) / 2 := by
      rw [nor_cen _ _ hh]; simp only [hc]
      have := sg_sq s; rw [(sg_flip s).1]; linear_combination (r * (1 - Real.cos (π / n)) / 2) * this
    have ss : ⟪nor n r h (.inl s), cen h s⟫ = h / 2 := by rw [nor_cen _ _ hh]; simp only [sg_sq]; ring
    obtain ⟨α, β, γ, e, e1, e2, e3⟩ := lp (A := pt n r h (c - 1)) (B := cen h s) (D := pt n r h (c + 1))
      (l₁ := !₂[C c - C (c + 2), S c - S (c + 2), 0])
      (l₂ := (h / 2)⁻¹ • nor n r h (.inl s) - b⁻¹ • nor n r h (.inr c))
      (l₃ := !₂[C c - C (c - 2), S c - S (c - 2), 0])
      (by rw [ho, show c - 1 - c = -1 by ring, show c - 1 - (c + 2) = -3 by ring, cm1, cm3]
          exact mul_pos hr (by linarith))
      (ho' _)
      (by rw [ho, show c + 1 - c = 1 by ring, show c + 1 - (c + 2) = -1 by ring, cm1, c1.1]; ring)
      (by rw [inner_sub_left, inner_smul_left, inner_smul_left, cs, ss]
          simp only [conj_trivial]
          rw [inv_mul_cancel₀ (by positivity), sub_pos, inv_mul_lt_iff₀ b0, hb]
          have := mul_pos hr (by linarith : 0 < Real.cos (π / n)); linarith)
      (by rw [inner_sub_left, inner_smul_left, inner_smul_left, eq i1, eq j1, o1, o2]
          simp only [conj_trivial]
          rw [inv_mul_cancel₀ (by positivity), inv_mul_cancel₀ b0.ne', sub_self])
      (by rw [inner_sub_left, inner_smul_left, inner_smul_left, eq i2, eq j2, o1, o2]
          simp only [conj_trivial]
          rw [inv_mul_cancel₀ (by positivity), inv_mul_cancel₀ b0.ne', sub_self])
      (by rw [ho, show c + 1 - c = 1 by ring, show c + 1 - (c - 2) = 3 by ring, c1.1]
          exact mul_pos hr (by linarith))
      (by rw [ho, show c - 1 - c = -1 by ring, show c - 1 - (c - 2) = 1 by ring, cm1, c1.1]; ring)
      (ho' _) x
    have hx' : ∀ y : ZMod (2 * n), ⟪(!₂[C c - C y, S c - S y, 0] : E), x⟫ = (C c * x 0 + S c * x 1) - (C y * x 0 + S y * x 1) := by
      intro y; rw [inn]; simp; ring
    have a0 : 0 ≤ α := by
      refine coef (k := ⟪(!₂[C c - C (c + 2), S c - S (c + 2), 0] : E), pt n r h (c - 1)⟫) ?_ ?_
      · rw [← e1, hx']; linarith [hcm _ p2]
      · rw [ho, show c - 1 - c = -1 by ring, show c - 1 - (c + 2) = -3 by ring, cm1, cm3]
        exact mul_pos hr (by linarith)
    have g0 : 0 ≤ γ := by
      refine coef (k := ⟪(!₂[C c - C (c - 2), S c - S (c - 2), 0] : E), pt n r h (c + 1)⟫) ?_ ?_
      · rw [← e3, hx']; linarith [hcm _ p3]
      · rw [ho, show c + 1 - c = 1 by ring, show c + 1 - (c - 2) = 3 by ring, c1.1]
        exact mul_pos hr (by linarith)
    have be0 : 0 ≤ β := by
      refine coef (k := ⟪(h / 2)⁻¹ • nor n r h (.inl s) - b⁻¹ • nor n r h (.inr c), cen h s⟫) ?_ ?_
      · rw [← e2, inner_sub_left, inner_smul_left, inner_smul_left]
        simp only [conj_trivial]
        have := hf (.inr c)
        simp only [o1, o2] at this
        rw [div_eq_inv_mul _ (h / 2), div_eq_inv_mul _ b] at this; linarith
      · rw [inner_sub_left, inner_smul_left, inner_smul_left, cs, ss]
        simp only [conj_trivial]
        rw [inv_mul_cancel₀ (by positivity), sub_pos, inv_mul_lt_iff₀ b0, hb]
        have := mul_pos hr (by linarith : 0 < Real.cos (π / n)); linarith
    have tot : α + β + γ ≤ 1 := by
      have := hx (.inl s)
      rw [e] at this
      simp only [inner_add_right, inner_smul_right, eq i1, eq i2, ss, o2] at this
      have h2 : 0 < h / 2 := by positivity
      by_contra c'; push Not at c'
      have := mul_lt_mul_of_pos_right c' h2; linarith
    rw [e]
    exact in_hull Kc z0 (mem _) (cm s) (mem _) a0 be0 g0 tot
  · -- the largest value is on a lateral face
    set s := par c + 1 with hs
    have i1 : inc n (.inl s) (c - 1) := (flip c).2
    have i2 : inc n (.inl s) (c + 1) := (flip c).1
    have i3 : ¬ inc n (.inl s) c := by
      intro k; have k : par c = par c + 1 := k; revert k; generalize par c = t; revert t; decide
    have j1 : inc n (.inr c) (c - 1) := Or.inl rfl
    have j2 : inc n (.inr c) c := Or.inr (Or.inl rfl)
    have j3 : inc n (.inr c) (c + 1) := Or.inr (Or.inr rfl)
    have n1 : ¬ inc n (.inr (c + 1)) (c - 1) := by
      rintro (k | k | k)
      · exact ne_small hn (k := 1) (by omega) (by omega) (by omega) (by push_cast; linear_combination -k)
      · exact ne_small hn (k := 2) (by omega) (by omega) (by omega) (by push_cast; linear_combination -k)
      · exact ne_small hn (k := 3) (by omega) (by omega) (by omega) (by push_cast; linear_combination -k)
    have n2 : ¬ inc n (.inr (c - 1)) (c + 1) := by
      rintro (k | k | k)
      · exact ne_small hn (k := 3) (by omega) (by omega) (by omega) (by push_cast; linear_combination k)
      · exact ne_small hn (k := 2) (by omega) (by omega) (by omega) (by push_cast; linear_combination k)
      · exact ne_small hn (k := 1) (by omega) (by omega) (by omega) (by push_cast; linear_combination k)
    have m1 : inc n (.inr (c + 1)) c := Or.inl (by ring)
    have m2 : inc n (.inr (c + 1)) (c + 1) := Or.inr (Or.inl rfl)
    have m3 : inc n (.inr (c - 1)) c := Or.inr (Or.inr (by ring))
    have m4 : inc n (.inr (c - 1)) (c - 1) := Or.inr (Or.inl rfl)
    have q1 : 0 < ⟪nor n r h (.inr c) - nor n r h (.inr (c + 1)), pt n r h (c - 1)⟫ := by
      rw [inner_sub_left, eq j1]; linarith [lt n1, o1 c, o1 (c + 1)]
    have q2 : 0 < ⟪b⁻¹ • nor n r h (.inr c) - (h / 2)⁻¹ • nor n r h (.inl s), pt n r h c⟫ := by
      rw [inner_sub_left, inner_smul_left, inner_smul_left, eq j2, o1]
      simp only [conj_trivial]
      rw [inv_mul_cancel₀ b0.ne', sub_pos, inv_mul_lt_iff₀ (by positivity)]
      have := lt i3; rw [o2] at this; linarith
    have q3 : 0 < ⟪nor n r h (.inr c) - nor n r h (.inr (c - 1)), pt n r h (c + 1)⟫ := by
      rw [inner_sub_left, eq j3]; linarith [lt n2, o1 c, o1 (c - 1)]
    obtain ⟨α, β, γ, e, e1, e2, e3⟩ := lp (A := pt n r h (c - 1)) (B := pt n r h c) (D := pt n r h (c + 1))
      q1 (by rw [inner_sub_left, eq j2, eq m1, o1, o1, sub_self]) (by rw [inner_sub_left, eq j3, eq m2, o1, o1, sub_self])
      q2 (by rw [inner_sub_left, inner_smul_left, inner_smul_left, eq j1, eq i1, o1, o2]
             simp only [conj_trivial]
             rw [inv_mul_cancel₀ b0.ne', inv_mul_cancel₀ (by positivity), sub_self])
      (by rw [inner_sub_left, inner_smul_left, inner_smul_left, eq j3, eq i2, o1, o2]
          simp only [conj_trivial]
          rw [inv_mul_cancel₀ b0.ne', inv_mul_cancel₀ (by positivity), sub_self])
      q3 (by rw [inner_sub_left, eq j1, eq m4, o1, o1, sub_self]) (by rw [inner_sub_left, eq j2, eq m3, o1, o1, sub_self]) x
    have side : ∀ y, ⟪nor n r h (.inr y), x⟫ ≤ ⟪nor n r h (.inr c), x⟫ := fun y => by
      have := hf (.inr y); simp only [o1] at this; exact (div_le_div_iff_of_pos_right b0).1 this
    have a0 : 0 ≤ α := by
      refine coef (a := α) ?_ q1
      rw [← e1, inner_sub_left]; linarith [side (c + 1)]
    have g0 : 0 ≤ γ := by
      refine coef (a := γ) ?_ q3
      rw [← e3, inner_sub_left]; linarith [side (c - 1)]
    have be0 : 0 ≤ β := by
      refine coef (a := β) ?_ q2
      rw [← e2, inner_sub_left, inner_smul_left, inner_smul_left]
      simp only [conj_trivial]
      have := hf (.inl s)
      simp only [o1, o2] at this
      rw [div_eq_inv_mul _ (h / 2), div_eq_inv_mul _ b] at this; linarith
    have tot : α + β + γ ≤ 1 := by
      have := hx (.inr c)
      rw [e] at this
      simp only [inner_add_right, inner_smul_right, eq j1, eq j2, eq j3, o1] at this
      by_contra c'; push Not at c'
      have := mul_lt_mul_of_pos_right c' b0; linarith
    rw [e]
    exact in_hull Kc z0 (mem _) (mem _) (mem _) a0 be0 g0 tot

/-- The polytope of Corollary 5.5: the hull of two congruent regular n-gons of circumradius r in
parallel planes at distance h, turned by π/n, is an n-antiprism. -/
noncomputable def solid : Realization (inc n) where
  p := pt n r h
  a := nor n r h
  b := off n r h
  hull := by
    apply Subset.antisymm
    · refine convexHull_min ?_ ?_
      · rintro _ ⟨c, rfl⟩ f; exact (val hn hr hh f c).1
      · rw [setOf_forall]
        exact convex_iInter fun f => convex_halfSpace_le (innerₛₗ ℝ _).isLinear _
    · exact fun x hx => half_in_hull hn hr hh hx
  inside := ⟨0, fun f => by
    obtain ⟨k1, -, -⟩ := cos_pos' hn
    rw [inner_zero_right]
    rcases f with s | x
    · change 0 < h / 2; positivity
    · change 0 < r * (1 + Real.cos (π / n)) / 2; positivity⟩
  facet f := by
    obtain ⟨k1, k2, k3⟩ := cos_pos' hn
    have V := val hn hr hh
    rcases f with s | c
    · refine ⟨cen h s, ?_, fun g hg => ?_⟩
      · rw [nor_cen _ _ hh]; simp only [sg_sq]; change h / 2 * 1 = h / 2; ring
      · rw [nor_cen _ _ hh]
        have rc := mul_pos hr (by linarith : 0 < Real.cos (π / n))
        have rc' := mul_pos hr (by linarith : 0 < 1 - Real.cos (π / n))
        rcases g with t | x
        · have : t ≠ s := fun e => hg (by rw [e])
          rcases sg_cases t s with ⟨e, -⟩ | ⟨-, e⟩
          · exact absurd e this
          · simp only [e]; change h / 2 * -1 < h / 2; linarith
        · change -(r * (1 - Real.cos (π / n)) / 2 * (sg (par x) * sg s)) < r * (1 + Real.cos (π / n)) / 2
          rcases sg_cases (par x) s with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> linarith
    · refine ⟨(1/3 : ℝ) • pt n r h (c - 1) + (1/3 : ℝ) • pt n r h c + (1/3 : ℝ) • pt n r h (c + 1), ?_, fun g hg => ?_⟩
      · simp only [inner_add_right, inner_smul_right, (V (.inr c) (c - 1)).2.1 (Or.inl rfl),
          (V (.inr c) c).2.1 (Or.inr (Or.inl rfl)), (V (.inr c) (c + 1)).2.1 (Or.inr (Or.inr rfl))]; ring
      · simp only [inner_add_right, inner_smul_right]
        have some : ¬ (inc n g (c - 1) ∧ inc n g c ∧ inc n g (c + 1)) := by
          rintro ⟨g1, g2, g3⟩
          rcases g with s | y
          · have a : par (c - 1) = s := g1
            have b : par c = s := g2
            rw [par_sub, par_one, b] at a; exact p2c s a
          · have w : window y = window c := by
              have sub : window c ⊆ window y := by
                intro z hz
                simp only [window, Finset.mem_insert, Finset.mem_singleton] at hz
                have : ∀ z, inc n (.inr y) z → z ∈ window y := fun z k => by
                  simp only [window, Finset.mem_insert, Finset.mem_singleton]; exact k
                rcases hz with rfl | rfl | rfl
                · exact this _ g1
                · exact this _ g2
                · exact this _ g3
              exact (Finset.eq_of_subset_of_card_le sub (by rw [(window_triple hn y).1, (window_triple hn c).1])).symm
            exact hg (by rw [window_inj hn w])
        have l1 := (V g (c - 1)).1; have l2 := (V g c).1; have l3 := (V g (c + 1)).1
        have st : ∀ z, ¬ inc n g z → ⟪nor n r h g, pt n r h z⟫ < off n r h g := fun z k =>
          lt_of_le_of_ne (V g z).1 fun e => k ((V g z).2.2 e)
        by_cases a1 : inc n g (c - 1)
        · by_cases a2 : inc n g c
          · have := st _ fun k => some ⟨a1, a2, k⟩; linarith
          · have := st _ a2; linarith
        · have := st _ a1; linarith
  vertex v := by
    obtain ⟨k1, k2, k3⟩ := cos_pos' hn
    have e : ∀ w, ⟪(!₂[C v, S v, 0] : E), pt n r h w⟫ = r * C (w - v) := by
      intro w; rw [inn, (Ring.sub w v).1]; simp [pt]; ring
    refine ⟨!₂[C v, S v, 0], r * (1 + Real.cos (π / n)) / 2, ?_, fun w hw => ?_⟩
    · rw [e, sub_self, Ring.zero.1]
      have := mul_lt_mul_of_pos_left k2 hr; linarith
    · rw [e]
      have le : C (w - v) ≤ Real.cos (π / n) := by
        by_cases a : w - v = 1
        · rw [a, c1.1]
        by_cases b : w - v = -1
        · rw [b, (Ring.neg _).1, c1.1]
        have := cos_lt (sub_ne_zero.2 hw) a b
        rw [show 2 * π / ((2 * n : ℕ) : ℝ) = π / n by push_cast; field_simp] at this
        exact this.le
      have := mul_le_mul_of_nonneg_left le hr.le
      have := mul_lt_mul_of_pos_left k2 hr; linarith
  inc_iff f v := (val hn hr hh f v).2

include hr hh in
/-- **Corollary 5.5**: both bases have the same weight, and all lateral faces have the same weight. -/
theorem equal_weights : (∀ s t, (solid hn hr hh).weight (.inl s) = (solid hn hr hh).weight (.inl t)) ∧
    ∀ x y, (solid hn hr hh).weight (.inr x) = (solid hn hr hh).weight (.inr y) := by
  obtain ⟨k1, k2, k3⟩ := cos_pos' hn
  have cs := Real.sin_sq_add_cos_sq (π / n)
  set L := rot (Real.cos (π / n)) (Real.sin (π / n)) (-1) (by linarith) (by norm_num) with hL
  have per : ∀ c, L (pt n r h c) = pt n r h (Equiv.addRight 1 c) := by
    intro c
    rw [hL, rot_apply, Equiv.coe_addRight]
    ext i
    fin_cases i
    · simp only [pt, (Ring.add c 1).1, c1.1, c1.2]; simp; ring
    · simp only [pt, (Ring.add c 1).2, c1.1, c1.2]; simp; ring
    · simp only [pt, par_add, par_one, (sg_flip _).1]; simp
  have st1 : ∀ s : ZMod 2, (solid hn hr hh).weight (.inl s) = (solid hn hr hh).weight (.inl (s + 1)) := by
    intro s
    refine ((solid hn hr hh).symm_perm L (Equiv.addRight 1) per (f := .inl s) (g := .inl (s + 1)) (fun x => ?_) rfl).2
    change ⟪nor n r h (.inl (s + 1)), L x⟫ = ⟪nor n r h (.inl s), x⟫
    rw [inn, inn, hL, rot_apply]; simp [nor, (sg_flip s).1]
  have st2 : ∀ x : ZMod (2 * n), (solid hn hr hh).weight (.inr x) = (solid hn hr hh).weight (.inr (x + 1)) := by
    intro x
    refine ((solid hn hr hh).symm_perm L (Equiv.addRight 1) per (f := .inr x) (g := .inr (x + 1)) (fun y => ?_) rfl).2
    change ⟪nor n r h (.inr (x + 1)), L y⟫ = ⟪nor n r h (.inr x), y⟫
    rw [inn, inn, hL, rot_apply]
    simp only [nor, (Ring.add x 1).1, (Ring.add x 1).2, c1.1, c1.2, par_add, par_one, (sg_flip _).1]
    simp
    linear_combination (C x * y 0 + S x * y 1) * cs
  constructor
  · intro s t
    have h01 : (solid hn hr hh).weight (.inl 0) = (solid hn hr hh).weight (.inl 1) := by have := st1 0; rwa [zero_add] at this
    rcases two s with rfl | rfl <;> rcases two t with rfl | rfl <;> simp [h01]
  · have all : ∀ k : ℕ, (solid hn hr hh).weight (.inr (0 : ZMod (2 * n))) = (solid hn hr hh).weight (.inr (k : ZMod (2 * n))) := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [ih, st2]; push_cast; rfl
    have all' : ∀ x : ZMod (2 * n), (solid hn hr hh).weight (.inr (0 : ZMod (2 * n))) = (solid hn hr hh).weight (.inr x) := by
      intro x; have := all x.val; rwa [ZMod.natCast_zmod_val] at this
    intro x y; rw [← all' x, ← all' y]

include hr hh in
/-- **Theorem 5.4 for the actual solids**: with solid-angle weights at the centroid every star of
such an antiprism is optimal, but for n ≥ 4 there are 4n optimal families and only 2n stars. -/
theorem tie : (∀ v, Optimal (inc n) (solid hn hr hh).weight (Realize.star (inc n) v)) ∧
    (4 ≤ n → {A | Optimal (inc n) (solid hn hr hh).weight A}.ncard = 4 * n ∧
      {A | Optimal (inc n) (solid hn hr hh).weight A ∧ ∃ v, A = Realize.star (inc n) v}.ncard = 2 * n) := by
  classical
  obtain ⟨e1, e2⟩ := equal_weights hn hr hh
  have p := (solid hn hr hh).weight_pos
  refine ⟨fun v => (tie_value hn (p (.inl 0)) (p (.inr 0)) (fun s => e1 s 0) (fun x => e2 x 0) v).1, fun h4 => ?_⟩
  obtain ⟨a, b⟩ := tie_count h4 (p (.inl 0)) (p (.inr 0)) (fun s => e1 s 0) (fun x => e2 x 0)
  constructor
  · refine Eq.trans ?_ a; rw [← Set.ncard_coe_finset]; congr 1; ext; simp
  · refine Eq.trans ?_ b; rw [← Set.ncard_coe_finset]; congr 1; ext; simp
end
end Anti
end Realize
