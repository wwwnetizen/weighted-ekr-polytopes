/-
  Proposition 8.8: every maximal intersecting family of the octahedron type is the only
  optimal family for the centroid weights of some realization.
-/
import EKR.Trig
set_option linter.all false
set_option linter.deprecated false

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Real
namespace Realize

/-! ### Renaming the faces and corners -/

section relabel
variable {F V : Type} {inc : F → V → Prop} [Fintype F] [DecidableEq F]

/-- the same solid with renamed faces and corners -/
noncomputable def Realization.relabel (R : Realization inc) (σ : F ≃ F) (τ : V ≃ V)
    (h : ∀ f v, inc (σ f) (τ v) ↔ inc f v) : Realization inc where
  p v := R.p (τ v)
  a f := R.a (σ f)
  b f := R.b (σ f)
  hull := by
    have : range (fun v => R.p (τ v)) = range R.p := τ.surjective.range_comp R.p
    rw [this, R.hull]; ext x
    exact ⟨fun k f => k (σ f), fun k f => by have := k (σ.symm f); rwa [σ.apply_symm_apply] at this⟩
  inside := by obtain ⟨x, hx⟩ := R.inside; exact ⟨x, fun f => hx _⟩
  facet f := by
    obtain ⟨x, hx, k⟩ := R.facet (σ f)
    exact ⟨x, hx, fun g hg => k _ fun e => hg (σ.injective e)⟩
  vertex v := by
    obtain ⟨u, t, h1, h2⟩ := R.vertex (τ v)
    exact ⟨u, t, h1, fun w hw => h2 _ fun e => hw (τ.injective e)⟩
  inc_iff f v := by rw [← h, R.inc_iff]

theorem Realization.relabel_weight (R : Realization inc) (σ : F ≃ F) (τ : V ≃ V)
    (h : ∀ f v, inc (σ f) (τ v) ↔ inc f v) (f : F) : (R.relabel σ τ h).weight f = R.weight (σ f) := by
  have hb : (R.relabel σ τ h).body = R.body := by
    unfold Realization.body; congr 1; exact τ.surjective.range_comp R.p
  have hc : (R.relabel σ τ h).centroid = R.centroid := by unfold Realization.centroid; rw [hb]
  have hf : (R.relabel σ τ h).face f = R.face (σ f) := by unfold Realization.face; rw [hb]; rfl
  unfold Realization.weight Realization.solid Realization.cone
  rw [hc, hf]

theorem wt_map (w : F → ℝ) (σ : F ≃ F) (A : Finset F) :
    wt (fun f => w (σ f)) A = wt w (A.map σ.toEmbedding) := by simp [wt, Finset.sum_map]

theorem inter_map {σ : F ≃ F} {τ : V ≃ V} (h : ∀ f v, inc (σ f) (τ v) ↔ inc f v) (A : Finset F) :
    Intersecting inc (A.map σ.toEmbedding) ↔ Intersecting inc A := by
  constructor
  · intro H f hf g hg
    obtain ⟨v, a, b⟩ := H (σ f) (Finset.mem_map_of_mem _ hf) (σ g) (Finset.mem_map_of_mem _ hg)
    refine ⟨τ.symm v, (h _ _).1 ?_, (h _ _).1 ?_⟩ <;> rwa [τ.apply_symm_apply]
  · intro H f hf g hg
    obtain ⟨f', hf', rfl⟩ := Finset.mem_map.1 hf
    obtain ⟨g', hg', rfl⟩ := Finset.mem_map.1 hg
    obtain ⟨v, a, b⟩ := H f' hf' g' hg'
    exact ⟨τ v, (h _ _).2 a, (h _ _).2 b⟩

theorem optimal_map {σ : F ≃ F} {τ : V ≃ V} (h : ∀ f v, inc (σ f) (τ v) ↔ inc f v) (w : F → ℝ)
    (A : Finset F) : Optimal inc (fun f => w (σ f)) A ↔ Optimal inc w (A.map σ.toEmbedding) := by
  unfold Optimal
  rw [inter_map h]
  refine and_congr_right fun _ => ⟨fun H B hB => ?_, fun H B hB => ?_⟩
  · have e : B = (B.map σ.symm.toEmbedding).map σ.toEmbedding := by ext x; simp
    rw [e] at hB ⊢
    have := H _ ((inter_map h _).1 hB)
    rwa [wt_map w σ, wt_map w σ] at this
  · rw [wt_map, wt_map]; exact H _ ((inter_map h _).2 hB)
end relabel

namespace OctaFamilies
open Solids (octa opp)

/-! ### The octahedron of Proposition 8.8, in exact arithmetic -/

/-- the corners: +1 = (3,0,-3), +2 = (1,3,-3), +3 = (-2,-2,3), -1 = (-2,3,1), -2 = (1,-3,2), -3 = (3,2,-1) -/
def pt : Fin 3 × Bool → Fin 3 → ℚ
  | (0, true) => ![3, 0, -3]
  | (1, true) => ![1, 3, -3]
  | (2, true) => ![-2, -2, 3]
  | (0, false) => ![-2, 3, 1]
  | (1, false) => ![1, -3, 2]
  | (2, false) => ![3, 2, -1]

def qd (x y : Fin 3 → ℚ) : ℚ := x 0 * y 0 + x 1 * y 1 + x 2 * y 2
def qc (x y : Fin 3 → ℚ) : Fin 3 → ℚ := ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]
def qdet (f : Fin 3 → Bool) : ℚ := qd (qc (pt (0, f 0)) (pt (1, f 1))) (pt (2, f 2))
/-- the vector ν with ν·x = 1 on the face -/
def nu (f : Fin 3 → Bool) (j : Fin 3) : ℚ :=
  (qc (pt (0, f 0)) (pt (1, f 1)) j + qc (pt (1, f 1)) (pt (2, f 2)) j + qc (pt (2, f 2)) (pt (0, f 0)) j) / qdet f

noncomputable def cast (x : Fin 3 → ℚ) : E := !₂[(x 0 : ℝ), (x 1 : ℝ), (x 2 : ℝ)]
theorem cast_inn (x y : Fin 3 → ℚ) : ⟪cast x, cast y⟫ = ((qd x y : ℚ) : ℝ) := by
  rw [inn, qd]; simp [cast]
noncomputable def P (v : Fin 3 × Bool) : E := cast (pt v)
noncomputable def N (f : Fin 3 → Bool) : E := cast (nu f)

theorem on_face : ∀ f v, octa f v → qd (nu f) (pt v) = 1 := by decide +kernel
theorem off_face : ∀ f v, ¬ octa f v → qd (nu f) (pt v) < 1 := by decide +kernel
theorem qdet_ne : ∀ f, qdet f ≠ 0 := by decide +kernel

theorem N_on {f v} (h : octa f v) : ⟪N f, P v⟫ = 1 := by
  rw [N, P, cast_inn, on_face f v h]; norm_num
theorem N_off {f v} (h : ¬ octa f v) : ⟪N f, P v⟫ < 1 := by
  rw [N, P, cast_inn]; exact_mod_cast off_face f v h
theorem N_le (f v) : ⟪N f, P v⟫ ≤ 1 := by
  by_cases h : octa f v
  · exact (N_on h).le
  · exact (N_off h).le
theorem det_eq (f : Fin 3 → Bool) : det (P (0, f 0)) (P (1, f 1)) (P (2, f 2)) = ((qdet f : ℚ) : ℝ) := by
  rw [det, cr_inn, qdet, qd]; simp [P, cast, qc]
theorem det_ne (f : Fin 3 → Bool) : det (P (0, f 0)) (P (1, f 1)) (P (2, f 2)) ≠ 0 := by
  rw [det_eq]; exact_mod_cast qdet_ne f

/-- the face with the largest N f · x contains the direction x -/
theorem fan {f : Fin 3 → Bool} {x : E} (h : ∀ g, ⟪N g, x⟫ ≤ ⟪N f, x⟫) :
    ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = ⟪N f, x⟫ ∧
      x = α • P (0, f 0) + β • P (1, f 1) + γ • P (2, f 2) := by
  obtain ⟨α, β, γ, hx⟩ : ∃ α β γ : ℝ, x = α • P (0, f 0) + β • P (1, f 1) + γ • P (2, f 2) :=
    ⟨_, _, _, coords (det_ne f) x⟩
  have e : ∀ g, ⟪N g, x⟫ = α * ⟪N g, P (0, f 0)⟫ + β * ⟪N g, P (1, f 1)⟫ + γ * ⟪N g, P (2, f 2)⟫ := by
    intro g; rw [hx]; simp only [inner_add_right, inner_smul_right]
  have ef : ⟪N f, x⟫ = α + β + γ := by rw [e, N_on rfl, N_on rfl, N_on rfl]; ring
  have k0 := h (Function.update f 0 (!f 0))
  have k1 := h (Function.update f 1 (!f 1))
  have k2 := h (Function.update f 2 (!f 2))
  rw [ef, e] at k0 k1 k2
  have o0 : ⟪N (Function.update f 0 (!f 0)), P (0, f 0)⟫ < 1 := N_off (by simp [octa])
  have o1 : ⟪N (Function.update f 1 (!f 1)), P (1, f 1)⟫ < 1 := N_off (by simp [octa])
  have o2 : ⟪N (Function.update f 2 (!f 2)), P (2, f 2)⟫ < 1 := N_off (by simp [octa])
  rw [N_on (v := (1, f 1)) (by simp [octa]), N_on (v := (2, f 2)) (by simp [octa])] at k0
  rw [N_on (v := (0, f 0)) (by simp [octa]), N_on (v := (2, f 2)) (by simp [octa])] at k1
  rw [N_on (v := (0, f 0)) (by simp [octa]), N_on (v := (1, f 1)) (by simp [octa])] at k2
  refine ⟨α, β, γ, ?_, ?_, ?_, ef.symm, hx⟩
  · by_contra c; push Not at c; have := mul_pos_of_neg_of_neg c (sub_neg.2 o0); linarith
  · by_contra c; push Not at c; have := mul_pos_of_neg_of_neg c (sub_neg.2 o1); linarith
  · by_contra c; push Not at c; have := mul_pos_of_neg_of_neg c (sub_neg.2 o2); linarith

/-- a sum of normals that is largest at one corner only -/
def cut (v : Fin 3 × Bool) (j : Fin 3) : ℚ := ∑ f : Fin 3 → Bool, if octa f v then nu f j else 0
theorem cut_lt : ∀ v w, w ≠ v → qd (cut v) (pt w) < qd (cut v) (pt v) := by decide +kernel

theorem zero_mem : (0:E) ∈ convexHull ℝ (range P) := by
  have cv := convex_convexHull ℝ (range P)
  have mem : ∀ v, P v ∈ convexHull ℝ (range P) := fun v => subset_convexHull _ _ ⟨v, rfl⟩
  have e : (0:E) = ∑ i : Fin 4, (![7/22, 3/22, 3/22, 9/22] i : ℝ) •
      (![P (0, true), P (0, false), P (1, true), P (2, true)] : Fin 4 → E) i := by
    rw [Fin.sum_univ_four]
    ext i; fin_cases i <;> simp [P, cast, pt] <;> norm_num
  rw [e]
  refine cv.sum_mem (fun i _ => ?_) ?_ fun i _ => ?_
  · fin_cases i <;> norm_num
  · rw [Fin.sum_univ_four]; norm_num
  · fin_cases i <;> exact mem _

/-- **The octahedron of Proposition 8.8**, as a solid. -/
noncomputable def R : Realization octa where
  p := P
  a := N
  b _ := 1
  hull := by
    apply Subset.antisymm
    · refine convexHull_min ?_ ?_
      · rintro _ ⟨v, rfl⟩ f; exact N_le f v
      · rw [setOf_forall]
        exact convex_iInter fun f => convex_halfSpace_le (innerₛₗ ℝ _).isLinear _
    · intro x hx
      obtain ⟨f, hf⟩ := Finite.exists_max fun g => ⟪N g, x⟫
      obtain ⟨α, β, γ, a, b, c, s, e⟩ := fan hf
      have h1 : ⟪N f, x⟫ ≤ 1 := hx f
      have cv := convex_convexHull ℝ (range P)
      have mem : ∀ v, P v ∈ convexHull ℝ (range P) := fun v => subset_convexHull _ _ ⟨v, rfl⟩
      have e' : x = ∑ i : Fin 4, (![α, β, γ, 1 - α - β - γ] i) •
          (![P (0, f 0), P (1, f 1), P (2, f 2), 0] : Fin 4 → E) i := by
        rw [Fin.sum_univ_four]
        simp only [Matrix.cons_val, smul_zero, add_zero]
        exact e
      rw [e']
      refine cv.sum_mem (fun i _ => ?_) ?_ fun i _ => ?_
      · fin_cases i
        · exact a
        · exact b
        · exact c
        · change 0 ≤ 1 - α - β - γ; linarith
      · rw [Fin.sum_univ_four]; simp
      · fin_cases i
        · exact mem _
        · exact mem _
        · exact mem _
        · exact zero_mem
  inside := ⟨0, fun f => by simp⟩
  facet f := by
    refine ⟨(1/3 : ℝ) • P (0, f 0) + (1/3 : ℝ) • P (1, f 1) + (1/3 : ℝ) • P (2, f 2), ?_, fun g hg => ?_⟩
    · simp only [inner_add_right, inner_smul_right]
      rw [N_on rfl, N_on rfl, N_on rfl]; norm_num
    · simp only [inner_add_right, inner_smul_right]
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hg
      have lt : ⟪N g, P (i, f i)⟫ < 1 := N_off hi
      have l0 := N_le g (0, f 0); have l1 := N_le g (1, f 1); have l2 := N_le g (2, f 2)
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at lt <;> linarith
  vertex v := by
    have h : ∀ w, w ≠ v → ⟪cast (cut v), P w⟫ < ⟪cast (cut v), P v⟫ := fun w hw => by
      rw [P, P, cast_inn, cast_inn]; exact_mod_cast cut_lt v w hw
    have fin : ∀ᶠ t in 𝓝[<] ⟪cast (cut v), P v⟫, ∀ w, w ≠ v → ⟪cast (cut v), P w⟫ < t := by
      rw [eventually_all]; intro w
      by_cases e : w = v
      · exact Eventually.of_forall fun _ k => absurd e k
      · filter_upwards [(eventually_gt_nhds (h w e)).filter_mono nhdsWithin_le_nhds] with t ht _ using ht
    obtain ⟨t, h1, h2⟩ := (fin.and (eventually_mem_nhdsWithin (s := Iio ⟪cast (cut v), P v⟫))).exists
    exact ⟨cast (cut v), t, h2, h1⟩
  inc_iff f v := ⟨N_on, fun k => by by_contra c; exact (N_off c).ne k⟩

theorem cone_eq (f : Fin 3 → Bool) : R.cone 0 f = cone3 (P (0, f 0)) (P (1, f 1)) (P (2, f 2)) := by
  ext u
  rw [R.cone_iff (fun g => by change ⟪N g, 0⟫ < 1; simp)]
  change (0 < ⟪N f, u⟫ ∧ ∀ k, ⟪N k, u⟫ * (1 - ⟪N f, 0⟫) ≤ ⟪N f, u⟫ * (1 - ⟪N k, 0⟫)) ↔ _
  simp only [inner_zero_right, sub_zero, mul_one]
  constructor
  · rintro ⟨h0, h⟩
    obtain ⟨α, β, γ, a, b, c, -, e⟩ := fan h
    refine ⟨?_, α, β, γ, a, b, c, e⟩
    rintro rfl; simp at h0
  · rintro ⟨u0, α, β, γ, a, b, c, rfl⟩
    have p : 0 < α + β + γ := by
      refine lt_of_le_of_ne (by positivity) fun h => u0 ?_
      have : α = 0 ∧ β = 0 ∧ γ = 0 := ⟨by linarith, by linarith, by linarith⟩
      rw [this.1, this.2.1, this.2.2]; simp
    simp only [inner_add_right, inner_smul_right]
    rw [N_on (f := f) (v := (0, f 0)) rfl, N_on (f := f) (v := (1, f 1)) rfl, N_on (f := f) (v := (2, f 2)) rfl]
    refine ⟨by linarith, fun k => ?_⟩
    have := mul_le_mul_of_nonneg_left (N_le k (0, f 0)) a
    have := mul_le_mul_of_nonneg_left (N_le k (1, f 1)) b
    have := mul_le_mul_of_nonneg_left (N_le k (2, f 2)) c
    linarith

theorem solid_val (f : Fin 3 → Bool) : R.solid 0 f =
    2 * Complex.arg ⟨den (P (0, f 0)) (P (1, f 1)) (P (2, f 2)), ((|qdet f| : ℚ) : ℝ)⟩ / (4 * π) := by
  rw [Realization.solid_eq, cone_eq, solid_angle (det_ne f), det_eq]; push_cast; rfl

/-! ### Rational bounds -/

/-- lower and upper bounds for the lengths of the corners -/
def lb : Fin 3 × Bool → ℚ
  | (0, true) => 424264068711/100000000000
  | (1, true) => 435889894354/100000000000
  | (2, true) => 412310562561/100000000000
  | _ => 374165738677/100000000000
def ub (v : Fin 3 × Bool) : ℚ := lb v + 1/100000000000
theorem len_ok : ∀ v, 0 ≤ lb v ∧ 0 ≤ ub v ∧ lb v ^ 2 ≤ qd (pt v) (pt v) ∧ qd (pt v) (pt v) ≤ ub v ^ 2 := by decide +kernel
theorem len_bd (v) : ((lb v : ℚ) : ℝ) ≤ ‖P v‖ ∧ ‖P v‖ ≤ ((ub v : ℚ) : ℝ) := by
  obtain ⟨h1, h2, h3, h4⟩ := len_ok v
  have e : ‖P v‖ ^ 2 = ((qd (pt v) (pt v) : ℚ) : ℝ) := by rw [← cast_inn, ← real_inner_self_eq_norm_sq]; rfl
  have h1 : (0:ℝ) ≤ (lb v : ℚ) := by exact_mod_cast h1
  have h2 : (0:ℝ) ≤ (ub v : ℚ) := by exact_mod_cast h2
  have h3 : ((lb v : ℚ) : ℝ) ^ 2 ≤ ((qd (pt v) (pt v) : ℚ) : ℝ) := by exact_mod_cast h3
  have h4 : ((qd (pt v) (pt v) : ℚ) : ℝ) ≤ ((ub v : ℚ) : ℝ) ^ 2 := by exact_mod_cast h4
  rw [← e] at h3 h4
  exact ⟨le_of_sq_le_sq h3 (norm_nonneg _), le_of_sq_le_sq h4 h2⟩

def term (l u c : ℚ) : ℚ × ℚ := (min (c * l) (c * u), max (c * l) (c * u))
theorem term_ok {l u c : ℚ} {x : ℝ} (h1 : (l:ℝ) ≤ x) (h2 : x ≤ u) :
    (((term l u c).1 : ℚ) : ℝ) ≤ c * x ∧ (c:ℝ) * x ≤ ((term l u c).2 : ℚ) := by
  simp only [term]; push_cast
  rcases le_total (0:ℝ) c with h | h
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left h1 h), (mul_le_mul_of_nonneg_left h2 h).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left h2 h), (mul_le_mul_of_nonpos_left h1 h).trans (le_max_left _ _)⟩

def D (s : Bool) (f : Fin 3 → Bool) : ℚ :=
  let r : Fin 3 × Bool := (0, f 0); let t : Fin 3 × Bool := (1, f 1); let u : Fin 3 × Bool := (2, f 2)
  let c := fun x y => qd (pt x) (pt y)
  if s then ub r * ub t * ub u + (term (lb u) (ub u) (c r t)).2 + (term (lb r) (ub r) (c t u)).2 + (term (lb t) (ub t) (c u r)).2
  else lb r * lb t * lb u + (term (lb u) (ub u) (c r t)).1 + (term (lb r) (ub r) (c t u)).1 + (term (lb t) (ub t) (c u r)).1

theorem D_ok (f : Fin 3 → Bool) : ((D false f : ℚ) : ℝ) ≤ den (P (0, f 0)) (P (1, f 1)) (P (2, f 2)) ∧
    den (P (0, f 0)) (P (1, f 1)) (P (2, f 2)) ≤ ((D true f : ℚ) : ℝ) := by
  have h := len_bd
  have nn : ∀ v, (0:ℝ) ≤ (lb v : ℚ) := fun v => by exact_mod_cast (len_ok v).1
  have t1 := term_ok (c := qd (pt (0, f 0)) (pt (1, f 1))) (h (2, f 2)).1 (h (2, f 2)).2
  have t2 := term_ok (c := qd (pt (1, f 1)) (pt (2, f 2))) (h (0, f 0)).1 (h (0, f 0)).2
  have t3 := term_ok (c := qd (pt (2, f 2)) (pt (0, f 0))) (h (1, f 1)).1 (h (1, f 1)).2
  have e : ∀ v w, ⟪P v, P w⟫ = ((qd (pt v) (pt w) : ℚ) : ℝ) := fun v w => cast_inn _ _
  have p1 : ((lb (0, f 0) : ℚ) : ℝ) * (lb (1, f 1) : ℚ) * (lb (2, f 2) : ℚ) ≤ ‖P (0, f 0)‖ * ‖P (1, f 1)‖ * ‖P (2, f 2)‖ :=
    mul_le_mul (mul_le_mul (h _).1 (h _).1 (nn _) (norm_nonneg _)) (h _).1 (nn _) (by positivity)
  have p2 : ‖P (0, f 0)‖ * ‖P (1, f 1)‖ * ‖P (2, f 2)‖ ≤ ((ub (0, f 0) : ℚ) : ℝ) * (ub (1, f 1) : ℚ) * (ub (2, f 2) : ℚ) :=
    mul_le_mul (mul_le_mul (h _).2 (h _).2 (norm_nonneg _) ((norm_nonneg _).trans (h _).2)) (h _).2 (norm_nonneg _)
      (mul_nonneg ((norm_nonneg _).trans (h _).2) ((norm_nonneg _).trans (h _).2))
  rw [den, e, e, e]
  simp only [D, if_true, Bool.false_eq_true, if_false]
  push_cast at *
  constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2]

/-- the angle arg, times 10⁸, rounded down -/
def ang8 (f : Fin 3 → Bool) : ℚ :=
  match f 0, f 1, f 2 with
  | true, true, true => 289225536
  | true, true, false => 13718217
  | true, false, true => 22465875
  | true, false, false => 46443392
  | false, true, true => 27841868
  | false, true, false => 30744150
  | false, false, true => 29839080
  | false, false, false => 168040400
def lw (f : Fin 3 → Bool) : ℚ := ang8 f / 10^8 / (2 * Trig.piH)
def hw (f : Fin 3 → Bool) : ℚ := (ang8 f + 3) / 10^8 / (2 * Trig.piL)
theorem arg_all : ∀ f, Trig.argOk |qdet f| |qdet f| (D false f) (D true f) (ang8 f / 10^8) ((ang8 f + 3) / 10^8) = true := by
  decide +kernel
theorem solid_bd (f : Fin 3 → Bool) : ((lw f : ℚ) : ℝ) ≤ R.solid 0 f ∧ R.solid 0 f ≤ ((hw f : ℚ) : ℝ) := by
  rw [solid_val]
  exact Trig.weight_bd (arg_all f) le_rfl le_rfl (D_ok f).1 (D_ok f).2

/-- the eight weights printed in the paper -/
def dec (f : Fin 3 → Bool) : ℚ :=
  match f 0, f 1, f 2 with
  | true, true, true => 0.4603
  | true, false, false => 0.0739
  | false, true, false => 0.0489
  | false, false, true => 0.0475
  | false, false, false => 0.2674
  | false, true, true => 0.0443
  | true, false, true => 0.0358
  | true, true, false => 0.0218
theorem dec_ok : ∀ f, dec f - 1/20000 ≤ lw f ∧ hw f ≤ dec f + 1/20000 := by decide +kernel
/-- **The decimals in Proposition 8.8**: seen from 0, the faces have the stated weights, rounded to four digits. -/
theorem decimals (f : Fin 3 → Bool) : |R.solid 0 f - ((dec f : ℚ) : ℝ)| ≤ 1/20000 := by
  obtain ⟨a, b⟩ := solid_bd f
  obtain ⟨c, d⟩ := dec_ok f
  have c : ((dec f : ℚ) : ℝ) - 1/20000 ≤ ((lw f : ℚ) : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).2 c; push_cast at this; exact this
  have d : ((hw f : ℚ) : ℝ) ≤ ((dec f : ℚ) : ℝ) + 1/20000 := by
    have := (Rat.cast_le (K := ℝ)).2 d; push_cast at this; exact this
  rw [abs_le]; constructor <;> linarith

/-- the family {+++, +--, -+-, --+} -/
def parity : Finset (Fin 3 → Bool) :=
  {![true, true, true], ![true, false, false], ![false, true, false], ![false, false, true]}
theorem parity_heavier : ∀ f ∈ parity, hw (opp f) < lw f := by decide +kernel
theorem parity_pairs : ∀ f, f ∈ parity ↔ opp f ∉ parity := by decide +kernel

/-- recentred at 0, this octahedron has `parity` as its only optimal family -/
theorem parity_wins : ∃ R' : Realization octa, ∀ A, Optimal octa R'.weight A ↔ A = parity := by
  obtain ⟨R', h⟩ := R.recentre (q := 0) (fun f => by change ⟪N f, 0⟫ < 1; simp)
  refine ⟨R', fun A => ?_⟩
  refine Solids.octa_unique R'.weight_pos parity parity_pairs (fun f hf => ?_) A
  rw [h, h]
  have : ((hw (opp f) : ℚ) : ℝ) < ((lw f : ℚ) : ℝ) := by exact_mod_cast parity_heavier f hf
  linarith [(solid_bd (opp f)).2, (solid_bd f).1]

/-! ### All maximal families -/

/-- turn the axes k times and change the signs s -/
def onF (k : Fin 3) (s : Fin 3 → Bool) : (Fin 3 → Bool) ≃ (Fin 3 → Bool) where
  toFun f i := xor (f (i + k)) (s i)
  invFun f i := xor (f (i - k)) (s (i - k))
  left_inv f := by ext i; simp
  right_inv f := by ext i; simp
def onV (k : Fin 3) (s : Fin 3 → Bool) : Fin 3 × Bool ≃ Fin 3 × Bool where
  toFun v := (v.1 - k, xor v.2 (s (v.1 - k)))
  invFun v := (v.1 + k, xor v.2 (s v.1))
  left_inv v := by simp
  right_inv v := by simp
theorem on_inc (k s) : ∀ f v, octa (onF k s f) (onV k s v) ↔ octa f v := by
  intro f v
  simp only [octa, onF, onV, Equiv.coe_fn_mk, sub_add_cancel]
  cases f v.1 <;> cases v.2 <;> cases s (v.1 - k) <;> decide

/-- Every family with one face from each opposite pair is, up to a renaming, the star at +1, the
family H of Theorem 7.3 or `parity`. -/
theorem three_kinds : ∀ A : Finset (Fin 3 → Bool), (∀ f, f ∈ A ↔ opp f ∉ A) → ∃ k s,
    A.map (onF k s).toEmbedding = Solids.star octa (0, true) ∨ A.map (onF k s).toEmbedding = Solids.H ∨
      A.map (onF k s).toEmbedding = parity := by
  decide +kernel

theorem maximal_pairs {A : Finset (Fin 3 → Bool)} (hA : Intersecting octa A)
    (hm : ∀ B, Intersecting octa B → A ⊆ B → B = A) : ∀ f, f ∈ A ↔ opp f ∉ A := by
  intro f
  refine ⟨Solids.not_both Solids.octa_opp hA (Solids.opp_ne f), fun h => ?_⟩
  have : Intersecting octa (insert f A) := by
    intro g hg g' hg'
    rcases Finset.mem_insert.1 hg with e | hg <;> rcases Finset.mem_insert.1 hg' with e' | hg'
    · rw [e, e']; exact ⟨(0, f 0), rfl, rfl⟩
    · rw [e]; exact (Solids.octa_opp.meet f g').2 (Or.inl fun e => h (e ▸ hg'))
    · obtain ⟨v, a, b⟩ := (Solids.octa_opp.meet f g).2 (Or.inl fun e => h (e ▸ hg))
      rw [e']; exact ⟨v, b, a⟩
    · exact hA g hg g' hg'
  rw [← hm _ this (Finset.subset_insert _ _)]; exact Finset.mem_insert_self _ _

/-- **Proposition 8.8.** Every maximal intersecting family of the octahedron type is the only
optimal family for the centroid weights of some realization. -/
theorem every_maximal_family (A : Finset (Fin 3 → Bool)) (hA : Intersecting octa A)
    (hm : ∀ B, Intersecting octa B → A ⊆ B → B = A) :
    ∃ R' : Realization octa, ∀ B, Optimal octa R'.weight B ↔ B = A := by
  obtain ⟨k, s, h⟩ := three_kinds A (maximal_pairs hA hm)
  have base : ∃ R₀ : Realization octa, ∀ B, Optimal octa R₀.weight B ↔ B = A.map (onF k s).toEmbedding := by
    have p1 : ∀ i, 0 < (![2, 1, 1] : Fin 3 → ℝ) i := by intro i; fin_cases i <;> norm_num
    have p2 : ∀ i, 0 < (![2, 2, 2] : Fin 3 → ℝ) i := by intro i; fin_cases i <;> norm_num
    rcases h with h | h | h <;> rw [h]
    · exact ⟨Octa.P p1, fun B => (Octa.switch 2 (by norm_num) p1 p2 B).1⟩
    · exact ⟨Octa.P p2, fun B => (Octa.switch 2 (by norm_num) p1 p2 B).2⟩
    · exact parity_wins
  obtain ⟨R₀, h₀⟩ := base
  refine ⟨R₀.relabel (onF k s) (onV k s) (on_inc k s), fun B => ?_⟩
  rw [funext (R₀.relabel_weight (onF k s) (onV k s) (on_inc k s)), optimal_map (on_inc k s) R₀.weight, h₀]
  exact (Finset.map_injective _).eq_iff

/-- There are 16 of them. -/
theorem sixteen : (Finset.univ.filter fun A : Finset (Fin 3 → Bool) => ∀ f, f ∈ A ↔ opp f ∉ A).card = 16 := by
  decide +kernel
end OctaFamilies
end Realize
