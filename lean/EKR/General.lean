/-
  Proposition 4.1 (when stars win for every weighting), prisms with any number of
  sides, and the count for the regular octahedron.
-/
import Mathlib

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace General

/-! ## 1. Definitions: read these carefully, Lean trusts them -/

section
variable {F V : Type} [Fintype F] [DecidableEq F] (inc : F → V → Prop)
  [∀ f v, Decidable (inc f v)] (w : F → ℝ)

/-- Any two faces of the family have a common corner. (`inc f v`: corner v lies on f.) -/
def Intersecting (A : Finset F) : Prop := ∀ f ∈ A, ∀ g ∈ A, ∃ v, inc f v ∧ inc g v

def wt (A : Finset F) : ℝ := ∑ f ∈ A, w f

/-- All faces through the corner `v`. -/
def star (v : V) : Finset F := univ.filter fun f => inc f v

/-- A heaviest intersecting family. -/
def Optimal (A : Finset F) : Prop :=
  Intersecting inc A ∧ ∀ B, Intersecting inc B → wt w B ≤ wt w A

/-- Every intersecting family has a common corner. -/
def Conformal : Prop := ∀ A, Intersecting inc A → ∃ v, ∀ f ∈ A, inc f v

/-! ## 2. Proposition 4.1 -/

variable {inc w}

theorem star_intersecting (hne : ∀ f, ∃ v, inc f v) (v : V) :
    Intersecting inc (star inc v) := by
  intro f hf g hg
  exact ⟨v, by simpa [star] using hf, by simpa [star] using hg⟩

/-- An optimal family with a common corner is the whole star. -/
theorem optimal_eq_star (hne : ∀ f, ∃ v, inc f v) (hw : ∀ f, 0 < w f) {A : Finset F}
    (hA : Optimal inc w A) {v : V} (hv : ∀ f ∈ A, inc f v) : A = star inc v := by
  have sub : A ⊆ star inc v := fun f hf => by simpa [star] using hv f hf
  by_contra ne
  obtain ⟨f, f1, f2⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨sub, ne⟩)
  have := sum_lt_sum_of_subset (f := w) sub f1 f2 (hw f) (fun g _ _ => (hw g).le)
  have := hA.2 _ (star_intersecting hne v)
  unfold wt at this; linarith

theorem exists_optimal : ∃ A : Finset F, Optimal inc w A := by
  classical
  obtain ⟨A, hA, h⟩ := exists_max_image
    ((univ : Finset (Finset F)).filter fun A => Intersecting inc A) (wt w)
    ⟨∅, mem_filter.2 ⟨mem_univ _, fun f h => absurd h (notMem_empty f)⟩⟩
  exact ⟨A, by simpa using hA, fun B hB => h B (by simpa using hB)⟩

/-- **Proposition 4.1.** These are equivalent: (i) every intersecting family has a common
corner; (ii) for every positive weighting all optimal families are stars; (iii) for every
positive weighting some star is optimal. -/
theorem stars_win_iff [Nonempty V] (hne : ∀ f, ∃ v, inc f v) : List.TFAE
    [Conformal inc,
     ∀ w : F → ℝ, (∀ f, 0 < w f) → ∀ A, Optimal inc w A → ∃ v, A = star inc v,
     ∀ w : F → ℝ, (∀ f, 0 < w f) → ∃ v, Optimal inc w (star inc v)] := by
  tfae_have 1 → 2 := by
    intro h w hw A hA
    obtain ⟨v, hv⟩ := h A hA.1
    exact ⟨v, optimal_eq_star hne hw hA hv⟩
  tfae_have 2 → 3 := by
    intro h w hw
    obtain ⟨A, hA⟩ := exists_optimal (inc := inc) (w := w)
    obtain ⟨v, rfl⟩ := h w hw A hA
    exact ⟨v, hA⟩
  tfae_have 3 → 1 := by
    intro h K hK
    by_contra c
    push Not at c
    -- weight 1 on K and a tiny weight elsewhere
    have m0 : (0:ℝ) < Fintype.card F + 1 := by positivity
    set e : ℝ := 1 / (Fintype.card F + 1) with he
    have e0 : 0 < e := by positivity
    obtain ⟨v, hv⟩ := h (fun f => if f ∈ K then 1 else e) (fun f => by
      split_ifs <;> [exact one_pos; exact e0])
    obtain ⟨f, fK, hf⟩ := c v
    have h1 := hv.2 K hK
    have h2 : wt (fun f => if f ∈ K then (1:ℝ) else e) K = K.card := by
      unfold wt; rw [sum_congr rfl fun f hf => ite_eq_left hf]; simp
    have h3 : wt (fun f => if f ∈ K then (1:ℝ) else e) (star inc v)
        ≤ (K.card - 1) + Fintype.card F * e := by
      unfold wt
      rw [← sum_filter_add_sum_filter_not (star inc v) (· ∈ K)]
      apply add_le_add
      · rw [sum_congr rfl fun f hf => ite_eq_left (mem_filter.1 hf).2]
        have sub : (star inc v).filter (· ∈ K) ⊆ K.erase f := by
          intro g hg
          simp only [star, mem_filter, mem_univ, true_and] at hg
          exact mem_erase.2 ⟨fun q => hf (q ▸ hg.1), hg.2⟩
        have := card_le_card sub
        rw [card_erase_of_mem fK] at this
        have pos : 1 ≤ K.card := card_pos.2 ⟨f, fK⟩
        have : (((star inc v).filter (· ∈ K)).card : ℝ) ≤ (K.card : ℝ) - 1 := by
          have := (Nat.cast_le (α := ℝ)).2 this
          rwa [Nat.cast_sub pos, Nat.cast_one] at this
        simpa using this
      · rw [sum_congr rfl fun f hf => ite_eq_right (mem_filter.1 hf).2, sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ _) e0.le
    have h4 : Fintype.card F * e < 1 := by
      rw [he, mul_one_div, div_lt_one m0]; linarith
    rw [h2] at h1; linarith
  tfae_finish

end

/-! ## 3. Prisms with n sides

`inl j` are the two bases, `inr i` the sides (i modulo n). The corners are (j, i), and
side i contains the corners i and i+1 of both bases. -/

abbrev prism (n : ℕ) : Fin 2 ⊕ ZMod n → Fin 2 × ZMod n → Prop
  | .inl j, v => v.1 = j
  | .inr i, v => v.2 = i ∨ v.2 = i + 1

instance (n : ℕ) : ∀ f v, Decidable (prism n f v)
  | .inl _, _ => inferInstanceAs (Decidable (_ = _))
  | .inr _, _ => inferInstanceAs (Decidable (_ ∨ _))

theorem small_ne_zero {n k : ℕ} (hn : 4 ≤ n) (h0 : 0 < k) (h3 : k ≤ 3) : (k : ZMod n) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => by have := Nat.le_of_dvd h0 h; omega

/-- For n ≥ 4 every intersecting family of faces of an n-prism has a common corner. -/
theorem prism_conformal {n : ℕ} (hn : 4 ≤ n) : Conformal (prism n) := by
  intro A hA
  have one := small_ne_zero (k := 1) hn (by norm_num) (by norm_num)
  have two := small_ne_zero (k := 2) hn (by norm_num) (by norm_num)
  have three := small_ne_zero (k := 3) hn (by norm_num) (by norm_num)
  push_cast at one two three
  -- two sides that meet are equal or neighbours
  have near : ∀ i k, Sum.inr i ∈ A → Sum.inr k ∈ A → k = i ∨ k = i + 1 ∨ i = k + 1 := by
    intro i k hi hk
    obtain ⟨⟨j, c⟩, h1, h2⟩ := hA _ hi _ hk
    simp only [prism] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact Or.inl (h2.symm.trans h1)
    · exact Or.inr (Or.inr (h1.symm.trans h2))
    · exact Or.inr (Or.inl (h2.symm.trans h1))
    · exact Or.inl (add_right_cancel (h2.symm.trans h1))
  obtain ⟨c, hc⟩ : ∃ c, ∀ i, Sum.inr i ∈ A → c = i ∨ c = i + 1 := by
    by_cases h : ∃ i, Sum.inr i ∈ A
    · obtain ⟨i, hi⟩ := h
      by_cases h' : Sum.inr (i + 1) ∈ A
      · refine ⟨i + 1, fun k hk => ?_⟩
        rcases near i k hi hk with e | e | e
        · exact Or.inr (by rw [e])
        · exact Or.inl e.symm
        · exfalso
          rcases near (i + 1) k h' hk with q | q | q
          · exact two (by linear_combination -q - e)
          · exact three (by linear_combination -q - e)
          · exact one (by linear_combination q - e)
      · refine ⟨i, fun k hk => ?_⟩
        rcases near i k hi hk with e | e | e
        · exact Or.inl e.symm
        · exact absurd (e ▸ hk) h'
        · exact Or.inr e
    · exact ⟨0, fun i hi => absurd ⟨i, hi⟩ h⟩
  by_cases h0 : (Sum.inl 0 : Fin 2 ⊕ ZMod n) ∈ A
  · refine ⟨(0, c), fun f hf => ?_⟩
    rcases f with j | i
    · obtain ⟨v, h1, h2⟩ := hA _ h0 _ hf
      exact h1.symm.trans h2
    · exact hc i hf
  · refine ⟨(1, c), fun f hf => ?_⟩
    rcases f with j | i
    · fin_cases j
      · exact absurd hf h0
      · rfl
    · exact hc i hf

theorem prism_face_has_corner (n : ℕ) : ∀ f, ∃ v, prism n f v
  | .inl j => ⟨(j, 0), rfl⟩
  | .inr i => ⟨(0, i), Or.inl rfl⟩

/-- **Prisms.** For n ≥ 4 and any positive weights, every optimal family is a star. -/
theorem prism_optimal {n : ℕ} [NeZero n] (hn : 4 ≤ n) {w : Fin 2 ⊕ ZMod n → ℝ}
    (hw : ∀ f, 0 < w f) {A : Finset (Fin 2 ⊕ ZMod n)} (hA : Optimal (prism n) w A) :
    ∃ v, A = star (prism n) v := by
  obtain ⟨v, hv⟩ := prism_conformal hn A hA.1
  exact ⟨v, optimal_eq_star (prism_face_has_corner n) hw hA hv⟩

/-- The star at (j, i+1) consists of the base j and the two sides i and i+1. -/
theorem prism_star {n : ℕ} [NeZero n] (j : Fin 2) (i : ZMod n) :
    star (prism n) (j, i + 1) = {.inl j, .inr i, .inr (i + 1)} := by
  ext f
  rcases f with k | k
  · simp [star, prism, eq_comm]
  · simp only [star, prism, mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
      Sum.inr.injEq, reduceCtorEq, false_or, add_left_inj]
    constructor
    · rintro (h | h)
      · exact Or.inr h.symm
      · exact Or.inl h.symm
    · rintro (h | h)
      · exact Or.inr h.symm
      · exact Or.inl h.symm

/-! ## 4. The regular octahedron: 16 optimal families, 6 of them stars -/

abbrev octa (f : Fin 3 → Bool) (v : Fin 3 × Bool) : Prop := f v.1 = v.2

/-- With equal weights: the heaviest intersecting families have four faces, there are
exactly 16 of them, and exactly 6 are stars. -/
theorem octa_counts :
    (∀ A : Finset (Fin 3 → Bool), Intersecting octa A → A.card ≤ 4) ∧
    (univ.filter fun A : Finset (Fin 3 → Bool) =>
      (∀ f ∈ A, ∀ g ∈ A, ∃ v, octa f v ∧ octa g v) ∧ A.card = 4).card = 16 ∧
    (univ.image (star octa)).card = 6 ∧ ∀ v, (star octa v).card = 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Intersecting; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end General

