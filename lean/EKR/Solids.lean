/-
  The disjoint-pairs lemma, the tetrahedron, triangular prism, cube and octahedron,
  and the theorem on the octahedra P(a,1,1) and P(a,a,a).
-/
import Mathlib

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace Solids

/-! ## 1. Definitions: read these carefully, Lean trusts them -/

section General
variable {F V : Type} [Fintype F] [DecidableEq F] (inc : F → V → Prop) (w : F → ℝ)

/-- Any two faces of the family have a common corner. (`inc f v`: corner v lies on f.) -/
def Intersecting (A : Finset F) : Prop := ∀ f ∈ A, ∀ g ∈ A, ∃ v, inc f v ∧ inc g v

/-- Total weight of a family. -/
def wt (A : Finset F) : ℝ := ∑ f ∈ A, w f

/-- All faces through the corner `v`. -/
def star [∀ f v, Decidable (inc f v)] (v : V) : Finset F := univ.filter fun f => inc f v

/-- A heaviest intersecting family. -/
def Optimal (A : Finset F) : Prop :=
  Intersecting inc A ∧ ∀ B, Intersecting inc B → wt w B ≤ wt w A

/-- `s f` is the face disjoint from `f`, or `f` itself if there is none. -/
structure Opposite (s : F → F) : Prop where
  invol : ∀ f, s (s f) = f
  meet : ∀ f g, (∃ v, inc f v ∧ inc g v) ↔ (g ≠ s f ∨ s f = f)

/-! ## 2. The disjoint-pairs lemma -/

/-- Twice the best contribution of the pair of `f`, shared between its two members. -/
noncomputable def best (s : F → F) (f : F) : ℝ :=
  if s f = f then 2 * w f else max (w f) (w (s f))

/-- The family takes every face without opposite, and a heaviest face of each pair. -/
def Picks (s : F → F) (A : Finset F) : Prop :=
  ∀ f, (s f = f → f ∈ A) ∧ (s f ≠ f → ((f ∈ A ↔ s f ∉ A) ∧ (f ∈ A → w (s f) ≤ w f)))

variable {inc w}

theorem twice {s : F → F} (hs : Opposite inc s) (A : Finset F) :
    2 * wt w A = ∑ f, ((if f ∈ A then w f else 0) + (if s f ∈ A then w (s f) else 0)) := by
  have e : ∑ f, (if s f ∈ A then w (s f) else 0) = ∑ f, (if f ∈ A then w f else 0) :=
    Equiv.sum_comp (Function.Involutive.toPerm s hs.invol) (fun f => if f ∈ A then w f else 0)
  rw [sum_add_distrib, e, wt, ← sum_filter, filter_mem_eq_inter, univ_inter]; ring

theorem not_both {s : F → F} (hs : Opposite inc s) {A : Finset F} (hA : Intersecting inc A)
    {f : F} (hf : s f ≠ f) (h1 : f ∈ A) : s f ∉ A := fun h2 => by
  rcases (hs.meet f (s f)).1 (hA f h1 _ h2) with h | h
  · exact h rfl
  · exact hf h

theorem term_le {s : F → F} (hs : Opposite inc s) (hw : ∀ f, 0 < w f) {A : Finset F}
    (hA : Intersecting inc A) (f : F) :
    (if f ∈ A then w f else 0) + (if s f ∈ A then w (s f) else 0) ≤ best w s f := by
  have := hw f; have := hw (s f)
  unfold best
  by_cases h : s f = f
  · simp only [h, ite_true]; split_ifs <;> linarith
  · rw [ite_eq_right h]
    have := le_max_left (w f) (w (s f)); have := le_max_right (w f) (w (s f))
    by_cases h1 : f ∈ A
    · simp only [h1, not_both hs hA h h1, ite_true, ite_false]; linarith
    · simp only [h1, ite_false]; split_ifs <;> linarith

/-- Upper bound for every intersecting family. -/
theorem le_best {s : F → F} (hs : Opposite inc s) (hw : ∀ f, 0 < w f) {A : Finset F}
    (hA : Intersecting inc A) : wt w A ≤ (∑ f, best w s f) / 2 := by
  have := sum_le_sum fun f (_ : f ∈ univ) => term_le hs hw hA f
  rw [← twice hs] at this; linarith

theorem picks_intersecting {s : F → F} (hs : Opposite inc s) {A : Finset F}
    (h : Picks w s A) : Intersecting inc A := by
  intro f hf g hg
  rw [hs.meet]
  by_cases e : s f = f
  · exact Or.inr e
  · left; rintro rfl; exact (((h f).2 e).1.1 hf) hg

theorem picks_weight {s : F → F} (hs : Opposite inc s) {A : Finset F} (h : Picks w s A) :
    wt w A = (∑ f, best w s f) / 2 := by
  have : 2 * wt w A = ∑ f, best w s f := by
    rw [twice hs]
    refine sum_congr rfl fun f _ => ?_
    unfold best
    by_cases e : s f = f
    · simp only [e, (h f).1 e, ite_true]; ring
    · rw [ite_eq_right e]
      obtain ⟨h1, h2⟩ := (h f).2 e
      by_cases m : f ∈ A
      · simp [m, h1.1 m, max_eq_left (h2 m)]
      · have m' : s f ∈ A := by by_contra c; exact m (h1.2 c)
        have e' : s (s f) ≠ s f := by rw [hs.invol]; exact fun c => e c.symm
        have := ((h (s f)).2 e').2 m'
        rw [hs.invol] at this
        simp [m, m', max_eq_right this]
  linarith

theorem picks_of_weight {s : F → F} (hs : Opposite inc s) (hw : ∀ f, 0 < w f) {A : Finset F}
    (hA : Intersecting inc A) (h : wt w A = (∑ f, best w s f) / 2) : Picks w s A := by
  have hsum : ∑ f, ((if f ∈ A then w f else 0) + (if s f ∈ A then w (s f) else 0))
      = ∑ f, best w s f := by rw [← twice hs]; linarith
  have eq := (sum_eq_sum_iff_of_le fun f _ => term_le hs hw hA f).1 hsum
  intro f
  have ef := eq f (mem_univ f)
  have p := hw f; have p' := hw (s f)
  unfold best at ef
  constructor
  · intro e
    by_contra c
    simp only [e, c, ite_true, ite_false] at ef; linarith
  · intro e
    rw [ite_eq_right e] at ef
    have l1 := le_max_left (w f) (w (s f)); have l2 := le_max_right (w f) (w (s f))
    refine ⟨⟨not_both hs hA e, fun c => ?_⟩, fun m => ?_⟩
    · by_contra c'
      simp only [c, c', ite_false] at ef; linarith
    · simp only [m, not_both hs hA e m, ite_true, ite_false] at ef; linarith

/-- There is always a family that picks a heaviest face from every pair. -/
theorem exists_picks {s : F → F} (hs : Opposite inc s) : ∃ A : Finset F, Picks w s A := by
  classical
  let e := Fintype.equivFin F
  refine ⟨univ.filter fun f => w (s f) < w f ∨ (w (s f) = w f ∧ e f ≤ e (s f)), fun f => ?_⟩
  simp only [mem_filter, mem_univ, true_and, hs.invol]
  refine ⟨fun h => Or.inr (by simp [h]), fun h => ⟨?_, fun c => ?_⟩⟩
  · have ne : e f ≠ e (s f) := fun c => h (e.injective c).symm
    rcases lt_trichotomy (w (s f)) (w f) with c | c | c
    · simp [c, c.le, c.ne', not_lt.2 c.le]
    · simp only [c, lt_irrefl, true_and, false_or, not_le]
      exact ⟨fun x => lt_of_le_of_ne x ne, le_of_lt⟩
    · simp [c, c.ne', not_lt.2 c.le]
  · rcases c with c | c
    · exact c.le
    · exact c.1.le

/-- **Disjoint pairs.** The optimal families are exactly those that take every face
without opposite and a heaviest face from each disjoint pair. -/
theorem optimal_iff {s : F → F} (hs : Opposite inc s) (hw : ∀ f, 0 < w f) (A : Finset F) :
    Optimal inc w A ↔ Picks w s A := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨B, hB⟩ := exists_picks (w := w) hs
    have := h2 B (picks_intersecting hs hB)
    rw [picks_weight hs hB] at this
    exact picks_of_weight hs hw h1 (le_antisymm (le_best hs hw h1) this)
  · intro h
    refine ⟨picks_intersecting hs h, fun B hB => ?_⟩
    rw [picks_weight hs h]; exact le_best hs hw hB

end General

/-! ## 3. Tetrahedron: face f lies opposite corner f -/

abbrev tetra (f v : Fin 4) : Prop := f ≠ v

theorem tetra_opp : Opposite tetra id := ⟨fun _ => rfl, by decide⟩

/-- All four faces form the unique optimal family. -/
theorem tetra_optimal {w : Fin 4 → ℝ} (hw : ∀ f, 0 < w f) (A : Finset (Fin 4)) :
    Optimal tetra w A ↔ A = univ := by
  rw [optimal_iff tetra_opp hw]
  simp [Picks, Finset.eq_univ_iff_forall]

/-- The star at v misses exactly the weight of face v, so no star is optimal and the
gap M - S is the smallest face weight. -/
theorem tetra_gap (w : Fin 4 → ℝ) (v : Fin 4) : wt w univ - wt w (star tetra v) = w v := by
  fin_cases v <;> simp [wt, star, Fin.sum_univ_four, sum_filter] <;> ring

/-! ## 4. Triangular prism: `inl j` are the bases, `inr i` the sides, and side i
misses the corners (j, i) -/

abbrev prism : Fin 2 ⊕ Fin 3 → Fin 2 × Fin 3 → Prop
  | .inl j, v => v.1 = j
  | .inr i, v => v.2 ≠ i

instance : ∀ f v, Decidable (prism f v)
  | .inl _, _ => inferInstanceAs (Decidable (_ = _))
  | .inr _, _ => inferInstanceAs (Decidable (_ ≠ _))

def otherBase : Fin 2 ⊕ Fin 3 → Fin 2 ⊕ Fin 3
  | .inl j => .inl (1 - j)
  | .inr i => .inr i

theorem prism_opp : Opposite prism otherBase := ⟨by decide, by decide⟩

/-- An optimal family consists of the three sides and a heaviest base. -/
theorem prism_optimal {w : Fin 2 ⊕ Fin 3 → ℝ} (hw : ∀ f, 0 < w f)
    (A : Finset (Fin 2 ⊕ Fin 3)) :
    Optimal prism w A ↔ ∃ j, w (.inl (1 - j)) ≤ w (.inl j) ∧
      A = {.inl j, .inr 0, .inr 1, .inr 2} := by
  rw [optimal_iff prism_opp hw]
  constructor
  · intro h
    have s0 := (h (.inr 0)).1 rfl
    have s1 := (h (.inr 1)).1 rfl
    have s2 := (h (.inr 2)).1 rfl
    have b0 := (h (.inl 0)).2 (by decide)
    have b1 := (h (.inl 1)).2 (by decide)
    simp only [otherBase, sub_zero, sub_self] at b0 b1
    by_cases c : Sum.inl 0 ∈ A
    · refine ⟨0, by simpa using b0.2 c, ?_⟩
      have := b0.1.1 c
      ext f; rcases f with j | i
      · fin_cases j <;> simp_all
      · fin_cases i <;> simp_all
    · have c1 : Sum.inl 1 ∈ A := by by_contra d; exact c (b0.1.2 d)
      refine ⟨1, by simpa using b1.2 c1, ?_⟩
      ext f; rcases f with j | i
      · fin_cases j <;> simp_all
      · fin_cases i <;> simp_all
  · rintro ⟨j, hj, rfl⟩ f
    rcases f with i | i
    · fin_cases i <;> fin_cases j <;> simp_all [otherBase]
    · fin_cases i <;> simp [otherBase]

/-- The star at (j, i) misses exactly the side i, compared with base j and all sides.
So no star is optimal, and M - S is the smallest side weight. -/
theorem prism_gap (w : Fin 2 ⊕ Fin 3 → ℝ) (j : Fin 2) (i : Fin 3) :
    wt w {.inl j, .inr 0, .inr 1, .inr 2} - wt w (star prism (j, i)) = w (.inr i) := by
  fin_cases j <;> fin_cases i <;>
    simp [wt, star, sum_filter, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring

/-! ## 5. Cube: corners are functions x, and the face (i, a) is x i = a -/

abbrev cube (f : Fin 3 × Bool) (x : Fin 3 → Bool) : Prop := x f.1 = f.2

theorem cube_opp : Opposite cube (fun f => (f.1, !f.2)) := ⟨by decide, by decide⟩

/-- The optimal families are exactly the stars at corners that choose a heaviest face
from each of the three opposite pairs. -/
theorem cube_optimal {w : Fin 3 × Bool → ℝ} (hw : ∀ f, 0 < w f) (A : Finset (Fin 3 × Bool)) :
    Optimal cube w A ↔ ∃ x, (∀ i, w (i, !x i) ≤ w (i, x i)) ∧ A = star cube x := by
  rw [optimal_iff cube_opp hw]
  constructor
  · intro h
    refine ⟨fun i => decide ((i, true) ∈ A), fun i => ?_, ?_⟩
    · have t := (h (i, true)).2 (by simp)
      have f := (h (i, false)).2 (by simp)
      by_cases c : (i, true) ∈ A
      · simpa [c] using t.2 c
      · have : (i, false) ∈ A := by by_contra d; exact c (t.1.2 d)
        simpa [c] using f.2 this
    · ext ⟨i, a⟩
      have t := ((h (i, true)).2 (by simp)).1
      cases a <;> simp_all [star, cube]
  · rintro ⟨x, hx, rfl⟩ ⟨i, a⟩
    have := hx i
    refine ⟨by simp, fun _ => ?_⟩
    cases a <;> cases e : x i <;> simp_all [star, cube]

/-! ## 6. Octahedron: a face is a triple of signs (true = plus), and the corner (i, a)
lies on the face f when f i = a -/

abbrev octa (f : Fin 3 → Bool) (v : Fin 3 × Bool) : Prop := f v.1 = v.2

abbrev opp (f : Fin 3 → Bool) : Fin 3 → Bool := fun i => !f i

theorem octa_opp : Opposite octa opp := ⟨by decide, by decide⟩

theorem opp_ne (f : Fin 3 → Bool) : opp f ≠ f := fun h => by simpa using congrFun h 0

/-- The optimal families choose a heaviest face from each opposite pair. -/
theorem octa_optimal {w : (Fin 3 → Bool) → ℝ} (hw : ∀ f, 0 < w f)
    (A : Finset (Fin 3 → Bool)) :
    Optimal octa w A ↔ ∀ f, (f ∈ A ↔ opp f ∉ A) ∧ (f ∈ A → w (opp f) ≤ w f) := by
  rw [optimal_iff octa_opp hw]
  simp [Picks, opp_ne]

/-- The star at v is optimal exactly when it contains every strictly heavier face. -/
theorem octa_star_optimal {w : (Fin 3 → Bool) → ℝ} (hw : ∀ f, 0 < w f) (v : Fin 3 × Bool) :
    Optimal octa w (star octa v) ↔ ∀ f, w (opp f) < w f → octa f v := by
  rw [octa_optimal hw]
  constructor
  · intro h f hf
    by_contra c
    have m : opp f ∈ star octa v := by
      simp only [star, mem_filter, mem_univ, true_and, octa, opp] at c ⊢
      cases e : f v.1 <;> cases e' : v.2 <;> simp_all
    have := (h (opp f)).2 m
    rw [octa_opp.invol] at this; linarith
  · intro h f
    constructor
    · simp only [star, mem_filter, mem_univ, true_and, octa, opp]
      cases f v.1 <;> cases v.2 <;> simp
    · intro m
      by_contra c
      have := h (opp f) (by rw [octa_opp.invol]; linarith)
      simp only [star, mem_filter, mem_univ, true_and, octa, opp] at m this
      cases e : f v.1 <;> simp_all

/-- If a family takes the strictly heavier face of every pair, it is the only optimum. -/
theorem octa_unique {w : (Fin 3 → Bool) → ℝ} (hw : ∀ f, 0 < w f) (H : Finset (Fin 3 → Bool))
    (h1 : ∀ f, f ∈ H ↔ opp f ∉ H) (h2 : ∀ f ∈ H, w (opp f) < w f)
    (A : Finset (Fin 3 → Bool)) : Optimal octa w A ↔ A = H := by
  rw [octa_optimal hw]
  constructor
  · intro h; ext f
    by_cases m : f ∈ H
    · simp only [m, iff_true]
      by_contra c
      have c' : opp f ∈ A := by by_contra d; exact c ((h f).1.2 d)
      have := (h (opp f)).2 c'
      rw [octa_opp.invol] at this
      linarith [h2 f m]
    · simp only [m, iff_false]
      intro c
      have m' : opp f ∈ H := by by_contra d; exact m ((h1 f).2 d)
      have := h2 _ m'
      rw [octa_opp.invol] at this
      linarith [(h f).2 c]
  · rintro rfl f; exact ⟨h1 f, fun m => (h2 f m).le⟩

/-! ## 7. The octahedra P(a₁,a₂,a₃) with solid-angle weights at the centroid

Corners: a_i e_i (sign plus) and -e_i (sign minus). Two facts are built into the
definitions and are not proved here: the centroid is ((a_i - 1)/4)_i, and the solid
angle of a triangle is 2 atan2(N, D) (van Oosterom and Strackee). -/

/-- Position of a corner on its axis. -/
noncomputable def pos (a : Fin 3 → ℝ) (b : Bool) (i : Fin 3) : ℝ := if b then a i else -1

noncomputable def centroid (a : Fin 3 → ℝ) (i : Fin 3) : ℝ := (a i - 1) / 4

/-- Vector from the centroid to the corner of the face `f` on axis `i`. -/
noncomputable def vec (a : Fin 3 → ℝ) (f : Fin 3 → Bool) (i j : Fin 3) : ℝ :=
  (if j = i then pos a (f i) i else 0) - centroid a j

noncomputable def dot (u v : Fin 3 → ℝ) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2
noncomputable def len (u : Fin 3 → ℝ) : ℝ := √(dot u u)

noncomputable def N (a : Fin 3 → ℝ) (f : Fin 3 → Bool) : ℝ :=
  |Matrix.det (Matrix.of (vec a f))|

noncomputable def D (a : Fin 3 → ℝ) (f : Fin 3 → Bool) : ℝ :=
  len (vec a f 0) * len (vec a f 1) * len (vec a f 2)
    + dot (vec a f 0) (vec a f 1) * len (vec a f 2)
    + dot (vec a f 1) (vec a f 2) * len (vec a f 0)
    + dot (vec a f 2) (vec a f 0) * len (vec a f 1)

/-- Solid angle 2 atan2(N, D) divided by 4π. -/
noncomputable def weight (a : Fin 3 → ℝ) (f : Fin 3 → Bool) : ℝ :=
  2 * Complex.arg ⟨D a f, N a f⟩ / (4 * Real.pi)

theorem arg_pos {x y : ℝ} (hy : 0 < y) : 0 < Complex.arg ⟨x, y⟩ := by
  have h0 : 0 ≤ Complex.arg ⟨x, y⟩ := Complex.arg_nonneg_iff.2 hy.le
  refine lt_of_le_of_ne h0 fun h => ?_
  have := (Complex.arg_eq_zero_iff.1 h.symm).2
  simp at this; linarith

/-- The angle comparison: larger N and smaller D give a larger angle. -/
theorem arg_lt {x y x' y' : ℝ} (hy : 0 < y) (hyy : y < y') (hx : x' < x) (h0 : 0 < x) :
    Complex.arg ⟨x, y⟩ < Complex.arg ⟨x', y'⟩ := by
  set z : ℂ := ⟨x, y⟩ with hz
  set z' : ℂ := ⟨x', y'⟩ with hz'
  have nz : z ≠ 0 := fun h => by have := congrArg Complex.im h; simp [hz] at this; linarith
  have nz' : z' ≠ 0 := fun h => by have := congrArg Complex.im h; simp [hz'] at this; linarith
  have p : 0 < ‖z‖ := norm_pos_iff.2 nz
  have p' : 0 < ‖z'‖ := norm_pos_iff.2 nz'
  by_contra c
  rw [not_lt] at c
  have b1 := arg_pos (x := x') (hy.trans hyy)
  have b2 := Complex.arg_le_pi z
  have s : 0 ≤ Real.sin (Complex.arg z - Complex.arg z') :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [Real.sin_sub, Complex.sin_arg, Complex.cos_arg nz', Complex.cos_arg nz,
    Complex.sin_arg] at s
  have e : z.im / ‖z‖ * (z'.re / ‖z'‖) - z.re / ‖z‖ * (z'.im / ‖z'‖)
      = (y * x' - x * y') / (‖z‖ * ‖z'‖) := by
    simp only [hz, hz']; field_simp
  rw [e] at s
  have : y * x' - x * y' < 0 := by nlinarith
  have := div_neg_of_neg_of_pos this (mul_pos p p')
  linarith

/-- Same N, smaller D: larger angle. -/
theorem arg_lt_same {x x' y : ℝ} (hy : 0 < y) (hx : x' < x) :
    Complex.arg ⟨x, y⟩ < Complex.arg ⟨x', y⟩ := by
  set z : ℂ := ⟨x, y⟩ with hz
  set z' : ℂ := ⟨x', y⟩ with hz'
  have nz : z ≠ 0 := fun h => by have := congrArg Complex.im h; simp [hz] at this; linarith
  have nz' : z' ≠ 0 := fun h => by have := congrArg Complex.im h; simp [hz'] at this; linarith
  have p : 0 < ‖z‖ := norm_pos_iff.2 nz
  have p' : 0 < ‖z'‖ := norm_pos_iff.2 nz'
  by_contra c
  rw [not_lt] at c
  have b1 := arg_pos (x := x') hy
  have b2 := Complex.arg_le_pi z
  have s : 0 ≤ Real.sin (Complex.arg z - Complex.arg z') :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [Real.sin_sub, Complex.sin_arg, Complex.cos_arg nz', Complex.cos_arg nz,
    Complex.sin_arg] at s
  have e : z.im / ‖z‖ * (z'.re / ‖z'‖) - z.re / ‖z‖ * (z'.im / ‖z'‖)
      = (y * x' - x * y) / (‖z‖ * ‖z'‖) := by
    simp only [hz, hz']; field_simp
  rw [e] at s
  have := div_neg_of_neg_of_pos (by nlinarith : y * x' - x * y < 0) (mul_pos p p')
  linarith

theorem weight_pos {a f} (h : 0 < N a f) : 0 < weight a f := by
  unfold weight; have := arg_pos (x := D a f) h; have := Real.pi_pos; positivity

theorem weight_lt {a f g} (h1 : 0 < N a f) (h2 : N a f < N a g) (h3 : D a g < D a f)
    (h4 : 0 < D a f) : weight a f < weight a g := by
  unfold weight
  have := arg_lt h1 h2 h3 h4
  have := Real.pi_pos
  apply div_lt_div_of_pos_right _ (by positivity); linarith

theorem len_eq {u : Fin 3 → ℝ} {x : ℝ} (hx : 0 ≤ x) (h : dot u u = x ^ 2) : len u = x := by
  rw [len, h, Real.sqrt_sq hx]

/-- All sign triples. -/
theorem all_faces {p : (Fin 3 → Bool) → Prop} (h : ∀ x y z, p ![x, y, z]) (f) : p f := by
  have : f = ![f 0, f 1, f 2] := by ext i; fin_cases i <;> rfl
  rw [this]; exact h _ _ _

/-! ### P(t,1,1): the star at t e₁ -/

theorem ND_one {t : ℝ} (ht : 1 < t) (x y z : Bool) :
    N ![t, 1, 1] ![x, y, z] = (if x then 3 * t + 1 else t + 3) / 4 ∧
    D ![t, 1, 1] ![x, y, z] = if x
      then (3 * t + 1) / 4 * (√(((t - 1) / 4) ^ 2 + 1) - (t - 1) / 4) ^ 2
      else (t + 3) / 4 * (√(((t - 1) / 4) ^ 2 + 1) + (t - 1) / 4) ^ 2 := by
  set R := √(((t - 1) / 4) ^ 2 + 1) with hR
  have R0 : 0 ≤ R := Real.sqrt_nonneg _
  have R2 : R ^ 2 = ((t - 1) / 4) ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have l0 : len (vec ![t, 1, 1] ![x, y, z] 0) = (if x then 3 * t + 1 else t + 3) / 4 := by
    apply len_eq
    · split_ifs <;> linarith
    · cases x <;> simp [dot, vec, pos, centroid] <;> ring
  have l1 : len (vec ![t, 1, 1] ![x, y, z] 1) = R := by
    apply len_eq R0
    rw [R2]; cases y <;> simp [dot, vec, pos, centroid] <;> ring
  have l2 : len (vec ![t, 1, 1] ![x, y, z] 2) = R := by
    apply len_eq R0
    rw [R2]; cases z <;> simp [dot, vec, pos, centroid] <;> ring
  constructor
  · unfold N
    rw [Matrix.det_fin_three]
    cases x <;> cases y <;> cases z <;> simp [vec, pos, centroid] <;>
      first
        | (rw [abs_of_pos (by linarith)]; ring)
        | (rw [abs_of_neg (by linarith)]; ring)
  · unfold D
    rw [l0, l1, l2]
    cases x <;> cases y <;> cases z <;> simp [dot, vec, pos, centroid] <;> ring

/-- **Theorem 7.3 (i).** On P(t,1,1) with t > 1 the star at t e₁ is the only optimal
family. -/
theorem switch_star {t : ℝ} (ht : 1 < t) (A : Finset (Fin 3 → Bool)) :
    Optimal octa (weight ![t, 1, 1]) A ↔ A = star octa (0, true) := by
  have R1 : (t - 1) / 4 < √(((t - 1) / 4) ^ 2 + 1) :=
    Real.lt_sqrt_of_sq_lt (by linarith)
  apply octa_unique
  · refine all_faces fun x y z => weight_pos ?_
    rw [(ND_one ht x y z).1]; split_ifs <;> linarith
  · decide
  · refine all_faces fun x y z m => ?_
    have hx : x = true := by simpa [star, octa] using m
    subst hx
    have e : opp ![true, y, z] = ![false, !y, !z] := by ext i; fin_cases i <;> rfl
    rw [e]
    obtain ⟨n1, d1⟩ := ND_one ht true y z
    obtain ⟨n2, d2⟩ := ND_one ht false (!y) (!z)
    simp only [ite_true, Bool.false_eq_true, ite_false] at n1 d1 n2 d2
    have h0 : 0 < √(((t - 1) / 4) ^ 2 + 1) := by linarith
    generalize √(((t - 1) / 4) ^ 2 + 1) = R at *
    -- compare after dividing N and D by the length of the first vector
    unfold weight
    rw [n1, n2, d1, d2]
    have s1 : Complex.arg ⟨(3 * t + 1) / 4 * (R - (t - 1) / 4) ^ 2, (3 * t + 1) / 4⟩
        = Complex.arg ⟨(R - (t - 1) / 4) ^ 2, 1⟩ := by
      rw [← Complex.arg_real_mul ⟨(R - (t - 1) / 4) ^ 2, 1⟩ (by linarith : (0:ℝ) < (3 * t + 1) / 4)]
      congr 1; apply Complex.ext <;> simp
    have s2 : Complex.arg ⟨(t + 3) / 4 * (R + (t - 1) / 4) ^ 2, (t + 3) / 4⟩
        = Complex.arg ⟨(R + (t - 1) / 4) ^ 2, 1⟩ := by
      rw [← Complex.arg_real_mul ⟨(R + (t - 1) / 4) ^ 2, 1⟩ (by linarith : (0:ℝ) < (t + 3) / 4)]
      congr 1; apply Complex.ext <;> simp
    rw [s1, s2]
    have : Complex.arg ⟨(R + (t - 1) / 4) ^ 2, 1⟩ < Complex.arg ⟨(R - (t - 1) / 4) ^ 2, 1⟩ := by
      have p : 0 < (R + (t - 1) / 4) ^ 2 := by positivity
      have lt : (R - (t - 1) / 4) ^ 2 < (R + (t - 1) / 4) ^ 2 := by nlinarith
      have hr := arg_lt_same one_pos lt
      exact hr
    have := Real.pi_pos
    apply div_lt_div_of_pos_right _ (by positivity); linarith

/-! ### P(t,t,t): the faces with at least two plus signs -/

/-- The family {+++, ++-, +-+, -++}. -/
def H : Finset (Fin 3 → Bool) := {![true, true, true], ![true, true, false],
  ![true, false, true], ![false, true, true]}

theorem H_no_common_corner : ¬ ∃ v, ∀ f ∈ H, octa f v := by decide

/-- The table of N and D in the proof, by the number of plus signs (scaled by 1/64). -/
noncomputable def nk (t : ℝ) : ℕ → ℝ
  | 3 => t ^ 2 * (t + 3) / 4
  | 2 => t * (t ^ 2 + t + 2) / 4
  | 1 => (2 * t ^ 2 + t + 1) / 4
  | _ => (3 * t + 1) / 4

noncomputable def dk (t A B : ℝ) : ℕ → ℝ
  | 3 => 4 * A * (3 - t) * (t + 1) / 64
  | 2 => ((6 * t ^ 2 + 4 * t + 6) * B - 2 * (t - 1) ^ 2 * A) / 64
  | 1 => ((6 * t ^ 2 + 4 * t + 6) * A - 2 * (t - 1) ^ 2 * B) / 64
  | _ => 4 * B * (3 * t - 1) * (t + 1) / 64

def plus (x y z : Bool) : ℕ := x.toNat + y.toNat + z.toNat

theorem ND_all {t A B : ℝ} (ht : 1 < t) (hA : 0 < A) (hB : 0 < B)
    (A2 : A ^ 2 = 11 * t ^ 2 + 2 * t + 3) (B2 : B ^ 2 = 3 * t ^ 2 + 2 * t + 11)
    (x y z : Bool) :
    N ![t, t, t] ![x, y, z] = nk t (plus x y z) ∧
    D ![t, t, t] ![x, y, z] = dk t A B (plus x y z) := by
  have l0 : len (vec ![t, t, t] ![x, y, z] 0) = (if x then A else B) / 4 := by
    apply len_eq (by split_ifs <;> positivity)
    cases x <;> simp [dot, vec, pos, centroid, div_pow, A2, B2] <;> ring
  have l1 : len (vec ![t, t, t] ![x, y, z] 1) = (if y then A else B) / 4 := by
    apply len_eq (by split_ifs <;> positivity)
    cases y <;> simp [dot, vec, pos, centroid, div_pow, A2, B2] <;> ring
  have l2 : len (vec ![t, t, t] ![x, y, z] 2) = (if z then A else B) / 4 := by
    apply len_eq (by split_ifs <;> positivity)
    cases z <;> simp [dot, vec, pos, centroid, div_pow, A2, B2] <;> ring
  constructor
  · unfold N
    rw [Matrix.det_fin_three]
    have sq (w v : ℝ) (hv : 0 ≤ v) (h : w = v ∨ w = -v) : |w| = v := by
      rcases h with rfl | rfl
      · exact abs_of_nonneg hv
      · rw [abs_neg, abs_of_nonneg hv]
    cases x <;> cases y <;> cases z <;> simp only [plus, Bool.toNat_true, Bool.toNat_false,
      Nat.reduceAdd, nk] <;> apply sq _ _ (by positivity) <;>
      simp [vec, pos, centroid] <;> first | (left; ring1) | (right; ring1)
  · unfold D
    rw [l0, l1, l2]
    cases x <;> cases y <;> cases z <;>
      simp [dot, vec, pos, centroid, plus, dk] <;>
      first
        | linear_combination (A / 64) * A2
        | linear_combination (B / 64) * A2
        | linear_combination (A / 64) * B2
        | linear_combination (B / 64) * B2

/-- **Theorem 7.3 (ii).** On P(t,t,t) with t > 1 the family H is the only optimal one.
It has no common corner, so M > S. -/
theorem switch_nonstar {t : ℝ} (ht : 1 < t) (F : Finset (Fin 3 → Bool)) :
    Optimal octa (weight ![t, t, t]) F ↔ F = H := by
  obtain ⟨A, hA, A2⟩ : ∃ A : ℝ, 0 < A ∧ A ^ 2 = 11 * t ^ 2 + 2 * t + 3 :=
    ⟨_, Real.sqrt_pos.2 (by positivity), Real.sq_sqrt (by positivity)⟩
  obtain ⟨B, hB, B2⟩ : ∃ B : ℝ, 0 < B ∧ B ^ 2 = 3 * t ^ 2 + 2 * t + 11 :=
    ⟨_, Real.sqrt_pos.2 (by positivity), Real.sq_sqrt (by positivity)⟩
  have t1 : 0 < t - 1 := by linarith
  have AB : B < A := by
    apply lt_of_pow_lt_pow_left₀ 2 hA.le; rw [A2, B2]; nlinarith
  have BA : A < t * B := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow, A2, B2]
    have : t ^ 2 * (3 * t ^ 2 + 2 * t + 11) - (11 * t ^ 2 + 2 * t + 3)
        = (t - 1) * ((t + 1) * (3 * t ^ 2 + 2 * t + 3)) := by ring
    have : 0 < (t - 1) * ((t + 1) * (3 * t ^ 2 + 2 * t + 3)) := by positivity
    linarith
  have ND := ND_all ht hA hB A2 B2
  have n0 : ∀ k, 0 < nk t k := fun k => by unfold nk; split <;> positivity
  have d1 : 0 < dk t A B 1 := by
    have : (6 * t ^ 2 + 4 * t + 6) * A - 2 * (t - 1) ^ 2 * B
      = (6 * t ^ 2 + 4 * t + 6) * (A - B) + 4 * (t + 1) ^ 2 * B := by ring
    simp only [dk]; rw [this]
    have : 0 < A - B := by linarith
    positivity
  have d0 : 0 < dk t A B 0 := by
    simp only [dk]
    have : 0 < 3 * t - 1 := by linarith
    positivity
  have n12 : nk t 1 < nk t 2 := by
    simp only [nk]
    have : t * (t ^ 2 + t + 2) - (2 * t ^ 2 + t + 1) = (t - 1) * (t ^ 2 + 1) := by ring
    have : 0 < (t - 1) * (t ^ 2 + 1) := by positivity
    linarith
  have n03 : nk t 0 < nk t 3 := by
    simp only [nk]
    have : t ^ 2 * (t + 3) - (3 * t + 1) = (t - 1) * (t ^ 2 + 4 * t + 1) := by ring
    have : 0 < (t - 1) * (t ^ 2 + 4 * t + 1) := by positivity
    linarith
  have d21 : dk t A B 2 < dk t A B 1 := by
    simp only [dk]
    have : ((6 * t ^ 2 + 4 * t + 6) * A - 2 * (t - 1) ^ 2 * B)
      - ((6 * t ^ 2 + 4 * t + 6) * B - 2 * (t - 1) ^ 2 * A)
      = (6 * t ^ 2 + 4 * t + 6 + 2 * (t - 1) ^ 2) * (A - B) := by ring
    have : 0 < (6 * t ^ 2 + 4 * t + 6 + 2 * (t - 1) ^ 2) * (A - B) := by
      have : 0 < A - B := by linarith
      positivity
    linarith
  have d30 : dk t A B 3 < dk t A B 0 := by
    simp only [dk]
    have : 4 * B * (3 * t - 1) * (t + 1) - 4 * A * (3 - t) * (t + 1)
      = 4 * (t + 1) * (3 * (t * B - A) + (t * A - B)) := by ring
    have : 0 < 4 * (t + 1) * (3 * (t * B - A) + (t * A - B)) := by
      have : 0 < t * B - A := by linarith
      have : 0 < t * A - B := by nlinarith
      positivity
    linarith
  apply octa_unique
  · refine all_faces fun x y z => weight_pos ?_
    rw [(ND x y z).1]; exact n0 _
  · decide
  · refine all_faces fun x y z m => ?_
    have e : opp ![x, y, z] = ![!x, !y, !z] := by ext i; fin_cases i <;> rfl
    rw [e]
    have c : (plus x y z = 3 ∧ plus (!x) (!y) (!z) = 0) ∨
        (plus x y z = 2 ∧ plus (!x) (!y) (!z) = 1) := by
      revert m; revert x y z; decide
    obtain ⟨a1, b1⟩ := ND x y z
    obtain ⟨a2, b2⟩ := ND (!x) (!y) (!z)
    rcases c with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> rw [c1] at a1 b1 <;> rw [c2] at a2 b2 <;>
      apply weight_lt <;> simp only [a1, a2, b1, b2] <;> first | exact n0 _ | assumption

end Solids

