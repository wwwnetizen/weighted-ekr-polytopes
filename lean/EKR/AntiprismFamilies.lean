/-
  Section 5: intersecting families on antiprisms.
-/
import EKR.Families
set_option linter.all false
set_option linter.deprecated false

open Finset
namespace Antiprisms
open Realize

/-- Vertex c of the ring: a_i = 2i, b_i = 2i+1. A base s contains the vertices of parity s,
the lateral face L_x contains x-1, x, x+1. So U_i = L_(2i+1) and D_i = L_(2i). -/
def inc (n : ℕ) : ZMod 2 ⊕ ZMod (2 * n) → ZMod (2 * n) → Prop
  | .inl s, c => ZMod.castHom (Dvd.intro n rfl) (ZMod 2) c = s
  | .inr x, c => c = x - 1 ∨ c = x ∨ c = x + 1

instance (n : ℕ) : ∀ f v, Decidable (inc n f v)
  | .inl _, _ => inferInstanceAs (Decidable (_ = _))
  | .inr _, _ => inferInstanceAs (Decidable (_ ∨ _ ∨ _))

variable {n : ℕ}
def Near (x y : ZMod (2 * n)) : Prop := ∃ d : ℤ, -2 ≤ d ∧ d ≤ 2 ∧ y = x + d

theorem small (hn : 3 ≤ n) {k : ℤ} (h1 : -6 ≤ k) (h2 : k ≤ 6) (h : (k : ZMod (2 * n)) = 0) :
    k = 0 ∨ (n = 3 ∧ (k = 6 ∨ k = -6)) := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  obtain ⟨m, hm⟩ := h
  push_cast at hm
  have hn' : (3:ℤ) ≤ n := by exact_mod_cast hn
  rcases lt_trichotomy m 0 with h | h | h
  · right
    have : m = -1 := by nlinarith
    subst this; constructor <;> [skip; right] <;> omega
  · left; subst h; simpa using hm
  · right
    have : m = 1 := by nlinarith
    subst this; constructor <;> [skip; left] <;> omega

theorem near_symm {x y : ZMod (2 * n)} (h : Near x y) : Near y x := by
  obtain ⟨d, h1, h2, rfl⟩ := h
  exact ⟨-d, by omega, by omega, by push_cast; ring⟩

/-- **Lemma 5.1**: lateral faces meet exactly when they are at most 2 apart in the ring. -/
theorem meet_iff (x y : ZMod (2 * n)) : (∃ v, inc n (.inr x) v ∧ inc n (.inr y) v) ↔ Near x y := by
  simp only [inc]
  constructor
  · rintro ⟨v, h1 | h1 | h1, h2 | h2 | h2⟩
    · exact ⟨0, by omega, by omega, by push_cast; linear_combination h1 - h2⟩
    · exact ⟨-1, by omega, by omega, by push_cast; linear_combination h1 - h2⟩
    · exact ⟨-2, by omega, by omega, by push_cast; linear_combination h1 - h2⟩
    · exact ⟨1, by omega, by omega, by push_cast; linear_combination h1 - h2⟩
    · exact ⟨0, by omega, by omega, by push_cast; linear_combination h1 - h2⟩
    · exact ⟨-1, by omega, by omega, by push_cast; linear_combination h1 - h2⟩
    · exact ⟨2, by omega, by omega, by push_cast; linear_combination h1 - h2⟩
    · exact ⟨1, by omega, by omega, by push_cast; linear_combination h1 - h2⟩
    · exact ⟨0, by omega, by omega, by push_cast; linear_combination h1 - h2⟩
  · rintro ⟨d, h1, h2, rfl⟩
    have : d = -2 ∨ d = -1 ∨ d = 0 ∨ d = 1 ∨ d = 2 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact ⟨x - 1, Or.inl rfl, Or.inr (Or.inr (by push_cast; ring))⟩
    · exact ⟨x, Or.inr (Or.inl rfl), Or.inr (Or.inr (by push_cast; ring))⟩
    · exact ⟨x, Or.inr (Or.inl rfl), Or.inr (Or.inl (by push_cast; ring))⟩
    · exact ⟨x, Or.inr (Or.inl rfl), Or.inl (by push_cast; ring)⟩
    · exact ⟨x + 1, Or.inr (Or.inr rfl), Or.inl (by push_cast; ring)⟩

def Clique (S : Finset (ZMod (2 * n))) : Prop := ∀ x ∈ S, ∀ y ∈ S, Near x y

/-- the window of c -/
def window (c : ZMod (2 * n)) : Finset (ZMod (2 * n)) := {c - 1, c, c + 1}
/-- three lateral faces that meet in pairs -/
def Triple (S : Finset (ZMod (2 * n))) : Prop := S.card = 3 ∧ Clique S

theorem window_triple (hn : 3 ≤ n) (c : ZMod (2 * n)) : Triple (window c) := by
  constructor
  · rw [window, card_eq_three]
    refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩ <;> intro h
    · have := small hn (k := 1) (by omega) (by omega) (by push_cast; linear_combination -h); omega
    · have := small hn (k := 2) (by omega) (by omega) (by push_cast; linear_combination -h); omega
    · have := small hn (k := 1) (by omega) (by omega) (by push_cast; linear_combination -h); omega
  · have : ∀ x ∈ window c, ∃ d : ℤ, -1 ≤ d ∧ d ≤ 1 ∧ x = c + d := by
      intro x hx
      simp only [window, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨-1, by omega, by omega, by push_cast; ring⟩
      · exact ⟨0, by omega, by omega, by push_cast; ring⟩
      · exact ⟨1, by omega, by omega, by push_cast; ring⟩
    intro x hx y hy
    obtain ⟨d, d1, d2, rfl⟩ := this x hx
    obtain ⟨e, e1, e2, rfl⟩ := this y hy
    exact ⟨e - d, by omega, by omega, by push_cast; ring⟩

/-- the offsets of pairwise near positions -/
theorem offs (hn : 3 ≤ n) {x : ZMod (2 * n)} {d e : ℤ} (d1 : -2 ≤ d) (d2 : d ≤ 2) (e1 : -2 ≤ e) (e2 : e ≤ 2)
    (h : Near (x + (d : ZMod (2 * n))) (x + e)) :
    (-2 ≤ e - d ∧ e - d ≤ 2) ∨ (n = 3 ∧ (e - d = 4 ∨ e - d = -4)) := by
  obtain ⟨k, k1, k2, h⟩ := h
  have := small hn (k := e - d - k) (by omega) (by omega) (by push_cast; linear_combination h)
  omega

/-- **Lemma 5.2**, first half: at most three lateral faces meet in pairs. -/
theorem clique_card (hn : 3 ≤ n) {S : Finset (ZMod (2 * n))} (hS : Clique S) : S.card ≤ 3 := by
  by_contra c
  push Not at c
  obtain ⟨T, hT, h4⟩ := exists_subset_card_eq (show 4 ≤ S.card by omega)
  obtain ⟨x, a, b, y, xa, xb, xy, ab, ay, by', rfl⟩ := card_eq_four.1 h4
  have K : ∀ p ∈ ({x, a, b, y} : Finset _), ∀ q ∈ ({x, a, b, y} : Finset _), Near p q :=
    fun p hp q hq => hS p (hT hp) q (hT hq)
  obtain ⟨p, p1, p2, rfl⟩ := K x (by simp) a (by simp)
  obtain ⟨q, q1, q2, rfl⟩ := K x (by simp) b (by simp)
  obtain ⟨r, r1, r2, rfl⟩ := K x (by simp) y (by simp)
  have o1 := offs (x := x) hn p1 p2 q1 q2 (K _ (by simp) _ (by simp))
  have o2 := offs (x := x) hn p1 p2 r1 r2 (K _ (by simp) _ (by simp))
  have o3 := offs (x := x) hn q1 q2 r1 r2 (K _ (by simp) _ (by simp))
  have n1 : p ≠ 0 := by rintro rfl; exact xa (by push_cast; ring)
  have n2 : q ≠ 0 := by rintro rfl; exact xb (by push_cast; ring)
  have n3 : r ≠ 0 := by rintro rfl; exact xy (by push_cast; ring)
  have n4 : p ≠ q := by rintro rfl; exact ab rfl
  have n5 : p ≠ r := by rintro rfl; exact ay rfl
  have n6 : q ≠ r := by rintro rfl; exact by' rfl
  omega

set_option maxHeartbeats 4000000 in
/-- **Lemma 5.2**, second half: three such faces form a window, or n = 3 and they are every
second face of the ring. -/
theorem triple_cases (hn : 3 ≤ n) {S : Finset (ZMod (2 * n))} (hS : Triple S) :
    (∃ c, S = window c) ∨ (n = 3 ∧ ∃ c, S = {c - 2, c, c + 2}) := by
  obtain ⟨h3, hC⟩ := hS
  obtain ⟨x, a, b, xa, xb, ab, rfl⟩ := card_eq_three.1 h3
  obtain ⟨p, p1, p2, rfl⟩ := hC x (by simp) a (by simp)
  obtain ⟨q, q1, q2, rfl⟩ := hC x (by simp) b (by simp)
  have o1 := offs (x := x) hn p1 p2 q1 q2 (hC _ (by simp) _ (by simp))
  have n1 : p ≠ 0 := by rintro rfl; exact xa (by push_cast; ring)
  have n2 : q ≠ 0 := by rintro rfl; exact xb (by push_cast; ring)
  have n4 : p ≠ q := by rintro rfl; exact ab rfl
  have key : (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1) ∨ (p = 1 ∧ q = -1) ∨ (p = -1 ∧ q = 1) ∨
    (p = -1 ∧ q = -2) ∨ (p = -2 ∧ q = -1) ∨ (n = 3 ∧ p = 2 ∧ q = -2) ∨ (n = 3 ∧ p = -2 ∧ q = 2) := by omega
  have fin : ∀ (c : ZMod (2 * n)) (i j k : ZMod (2 * n)), ({x + i, x + j, x + k} : Finset (ZMod (2 * n))) = {x + i, x + j, x + k} := fun _ _ _ _ => rfl
  rcases key with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩
  · left; refine ⟨x + 1, ?_⟩; rw [window]; push_cast
    rw [show x + 1 - 1 = x by ring, show x + 1 + 1 = x + 2 by ring]
  · left; refine ⟨x + 1, ?_⟩; rw [window]; push_cast
    rw [show x + 1 - 1 = x by ring, show x + 1 + 1 = x + 2 by ring, pair_comm (x + 2)]
  · left; refine ⟨x, ?_⟩; rw [window]; push_cast
    rw [show x + -1 = x - 1 by ring]; ext y; simp only [mem_insert, mem_singleton]; tauto
  · left; refine ⟨x, ?_⟩; rw [window]; push_cast
    rw [show x + -1 = x - 1 by ring]; ext y; simp only [mem_insert, mem_singleton]; tauto
  · left; refine ⟨x - 1, ?_⟩; rw [window]; push_cast
    rw [show x - 1 - 1 = x + -2 by ring, show x - 1 + 1 = x by ring, show x + -1 = x - 1 by ring]
    ext y; simp only [mem_insert, mem_singleton]; tauto
  · left; refine ⟨x - 1, ?_⟩; rw [window]; push_cast
    rw [show x - 1 - 1 = x + -2 by ring, show x - 1 + 1 = x by ring, show x + -1 = x - 1 by ring]
    ext y; simp only [mem_insert, mem_singleton]; tauto
  · right; refine ⟨h, x, ?_⟩; push_cast
    rw [show x + -2 = x - 2 by ring]; ext y; simp only [mem_insert, mem_singleton]; tauto
  · right; refine ⟨h, x, ?_⟩; push_cast
    rw [show x + -2 = x - 2 by ring]; ext y; simp only [mem_insert, mem_singleton]; tauto

/-- at most two faces that meet lie in a window -/
theorem small_in_window {S : Finset (ZMod (2 * n))} (hS : Clique S) (h : S.card ≤ 2) :
    ∃ c, S ⊆ window c := by
  have : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases this with h | h | h
  · exact ⟨0, by rw [card_eq_zero.1 h]; simp⟩
  · obtain ⟨x, rfl⟩ := card_eq_one.1 h
    exact ⟨x, by simp [window]⟩
  · obtain ⟨x, y, -, rfl⟩ := card_eq_two.1 h
    obtain ⟨d, d1, d2, rfl⟩ := hS x (by simp) y (by simp)
    have : d = -2 ∨ d = -1 ∨ d = 0 ∨ d = 1 ∨ d = 2 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · refine ⟨x - 1, ?_⟩; intro z; simp only [mem_insert, mem_singleton, window]
      rintro (rfl | rfl)
      · right; right; ring
      · left; push_cast; ring
    · refine ⟨x, ?_⟩; intro z; simp only [mem_insert, mem_singleton, window]
      rintro (rfl | rfl)
      · right; left; rfl
      · left; push_cast; ring
    · refine ⟨x, ?_⟩; intro z; simp only [mem_insert, mem_singleton, window]
      rintro (rfl | rfl)
      · right; left; rfl
      · right; left; push_cast; ring
    · refine ⟨x, ?_⟩; intro z; simp only [mem_insert, mem_singleton, window]
      rintro (rfl | rfl)
      · right; left; rfl
      · right; right; push_cast; ring
    · refine ⟨x + 1, ?_⟩; intro z; simp only [mem_insert, mem_singleton, window]
      rintro (rfl | rfl)
      · left; ring
      · right; right; push_cast; ring

/-- a base s together with lateral faces S -/
def fam (s : ZMod 2) (S : Finset (ZMod (2 * n))) : Finset (ZMod 2 ⊕ ZMod (2 * n)) :=
  Finset.disjSum {s} S

theorem base_meets (s : ZMod 2) (x : ZMod (2 * n)) : ∃ v, inc n (.inl s) v ∧ inc n (.inr x) v := by
  by_cases h : ZMod.castHom (Dvd.intro n rfl) (ZMod 2) x = s
  · exact ⟨x, h, Or.inr (Or.inl rfl)⟩
  · refine ⟨x + 1, ?_, Or.inr (Or.inr rfl)⟩
    change ZMod.castHom (Dvd.intro n rfl) (ZMod 2) (x + 1) = s
    rw [map_add, map_one]
    generalize ZMod.castHom (Dvd.intro n rfl) (ZMod 2) x = t at h ⊢
    revert t s; decide

theorem even_exists (s : ZMod 2) : ∃ v, inc n (.inl s) v := by
  obtain ⟨v, h, -⟩ := base_meets (n := n) s 0; exact ⟨v, h⟩

theorem fam_intersecting {s : ZMod 2} {S : Finset (ZMod (2 * n))} (hS : Clique S) :
    Intersecting (inc n) (fam s S) := by
  intro f hf g hg
  simp only [fam, mem_disjSum, mem_singleton] at hf hg
  rcases hf with ⟨s', hs', rfl⟩ | ⟨x, hx, rfl⟩ <;> rcases hg with ⟨t', ht', rfl⟩ | ⟨y, hy, rfl⟩ <;> (try subst hs') <;> (try subst ht')
  · obtain ⟨v, h⟩ := even_exists (n := n) _; exact ⟨v, h, h⟩
  · exact base_meets _ _
  · obtain ⟨v, a, b⟩ := base_meets _ x; exact ⟨v, b, a⟩
  · exact (meet_iff x y).2 (hS x hx y hy)

variable [NeZero n]
instance : NeZero (2 * n) := ⟨mul_ne_zero two_ne_zero (NeZero.ne n)⟩

theorem wt_fam (w : ZMod 2 ⊕ ZMod (2 * n) → ℝ) (s : ZMod 2) (S : Finset (ZMod (2 * n))) :
    wt w (fam s S) = w (.inl s) + ∑ x ∈ S, w (.inr x) := by
  rw [wt, fam, sum_disjSum, sum_singleton]

/-- Every intersecting family lies in a base together with three pairwise meeting lateral faces. -/
theorem in_fam (hn : 3 ≤ n) {A : Finset (ZMod 2 ⊕ ZMod (2 * n))} (hA : Intersecting (inc n) A) :
    ∃ s S, Triple S ∧ A ⊆ fam s S := by
  have hS : Clique A.toRight := fun x hx y hy =>
    (meet_iff x y).1 (hA _ (mem_toRight.1 hx) _ (mem_toRight.1 hy))
  obtain ⟨S, h1, h2⟩ : ∃ S, Triple S ∧ A.toRight ⊆ S := by
    rcases (clique_card hn hS).eq_or_lt with h | h
    · exact ⟨_, ⟨h, hS⟩, subset_rfl⟩
    · obtain ⟨c, hc⟩ := small_in_window hS (by omega)
      exact ⟨_, window_triple hn c, hc⟩
  obtain ⟨s, hs⟩ : ∃ s, A.toLeft ⊆ {s} := by
    by_cases h : A.toLeft.Nonempty
    · obtain ⟨s, hs⟩ := h
      refine ⟨s, fun t ht => ?_⟩
      obtain ⟨v, a, b⟩ := hA _ (mem_toLeft.1 hs) _ (mem_toLeft.1 ht)
      rw [mem_singleton, ← (show _ = t from b)]; exact a
    · rw [not_nonempty_iff_eq_empty] at h
      exact ⟨0, by rw [h]; simp⟩
  refine ⟨s, S, h1, fun f hf => ?_⟩
  rcases f with t | x
  · simpa [fam] using hs (mem_toLeft.2 hf)
  · simpa [fam] using h2 (mem_toRight.2 hf)

/-- **Proposition 5.3**: the optimal value is the heavier base plus the heaviest triple. -/
theorem max_value (hn : 3 ≤ n) {w : ZMod 2 ⊕ ZMod (2 * n) → ℝ} (hw : ∀ f, 0 < w f) {lam : ℝ}
    (hl : IsGreatest {x | ∃ S, Triple S ∧ x = ∑ c ∈ S, w (.inr c)} lam) :
    IsGreatest {x | ∃ A, Intersecting (inc n) A ∧ x = wt w A} (max (w (.inl 0)) (w (.inl 1)) + lam) := by
  constructor
  · obtain ⟨S, h1, h2⟩ := hl.1
    rcases max_choice (w (.inl 0)) (w (.inl 1)) with h | h
    · exact ⟨fam 0 S, fam_intersecting h1.2, by rw [wt_fam, h, h2]⟩
    · exact ⟨fam 1 S, fam_intersecting h1.2, by rw [wt_fam, h, h2]⟩
  · rintro _ ⟨A, hA, rfl⟩
    obtain ⟨s, S, h1, h2⟩ := in_fam hn hA
    have a := wt_mono (w := w) (fun f => (hw f).le) h2
    rw [wt_fam] at a
    have b := hl.2 ⟨S, h1, rfl⟩
    have c : w (.inl s) ≤ max (w (.inl 0)) (w (.inl 1)) := by
      have : s = 0 ∨ s = 1 := by clear h2 a; revert s; decide
      rcases this with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    linarith

omit [NeZero n] in
theorem mem_star' {F V : Type} [Fintype F] {i : F → V → Prop} [∀ f v, Decidable (i f v)] (f : F) (v : V) :
    f ∈ Realize.star i v ↔ i f v := by simp [Realize.star]

theorem star_eq (v : ZMod (2 * n)) :
    Realize.star (inc n) v = fam (ZMod.castHom (Dvd.intro n rfl) (ZMod 2) v) (window v) := by
  ext f
  rcases f with s | x
  · simp only [mem_star', inc, fam, inl_mem_disjSum, mem_singleton]
    exact ⟨Eq.symm, Eq.symm⟩
  · simp only [mem_star', inc, fam, inr_mem_disjSum, window, mem_insert, mem_singleton]
    constructor
    · rintro (h | h | h)
      · right; right; rw [h]; ring
      · right; left; exact h.symm
      · left; rw [h]; ring
    · rintro (h | h | h)
      · right; right; rw [h]; ring
      · right; left; exact h.symm
      · left; rw [h]; ring

omit [NeZero n] in
theorem fam_inj {s t : ZMod 2} {S T : Finset (ZMod (2 * n))} (h : fam s S = fam t T) : s = t ∧ S = T := by
  constructor
  · have : (Sum.inl s : ZMod 2 ⊕ ZMod (2 * n)) ∈ fam t T := by rw [← h]; simp [fam]
    simpa [fam] using this
  · ext x
    have : (Sum.inr x : ZMod 2 ⊕ ZMod (2 * n)) ∈ fam s S ↔ (Sum.inr x : ZMod 2 ⊕ ZMod (2 * n)) ∈ fam t T := by rw [h]
    simpa [fam] using this

omit [NeZero n] in
theorem window_inj (hn : 3 ≤ n) {c d : ZMod (2 * n)} (h : window c = window d) : c = d := by
  have m : ∀ x, x ∈ window c ↔ x ∈ window d := fun x => by rw [h]
  have e1 := (m (c - 1)).1 (by simp [window])
  have e2 := (m (c + 1)).1 (by simp [window])
  simp only [window, mem_insert, mem_singleton] at e1 e2
  rcases e1 with e1 | e1 | e1
  · linear_combination e1
  · exfalso
    rcases e2 with e2 | e2 | e2
    · have := small hn (k := 3) (by omega) (by omega) (by push_cast; linear_combination e2 - e1); omega
    · have := small hn (k := 2) (by omega) (by omega) (by push_cast; linear_combination e2 - e1); omega
    · have := small hn (k := 1) (by omega) (by omega) (by push_cast; linear_combination e2 - e1); omega
  · exfalso
    rcases e2 with e2 | e2 | e2
    · have := small hn (k := 4) (by omega) (by omega) (by push_cast; linear_combination e2 - e1); omega
    · have := small hn (k := 3) (by omega) (by omega) (by push_cast; linear_combination e2 - e1); omega
    · have := small hn (k := 2) (by omega) (by omega) (by push_cast; linear_combination e2 - e1); omega

section tie
variable {w : ZMod 2 ⊕ ZMod (2 * n) → ℝ} {g u : ℝ}

theorem optimal_iff (hn : 3 ≤ n) (hg : 0 < g) (hu : 0 < u) (h1 : ∀ s, w (.inl s) = g)
    (h2 : ∀ x, w (.inr x) = u) (A : Finset (ZMod 2 ⊕ ZMod (2 * n))) :
    Optimal (inc n) w A ↔ ∃ s S, Triple S ∧ A = fam s S := by
  have hw : ∀ f, 0 < w f := by rintro (s | x) <;> simp [h1, h2, hg, hu]
  have val : ∀ s S, Triple S → wt w (fam s S) = g + 3 * u := by
    intro s S hS; rw [wt_fam, h1, sum_congr rfl fun x _ => h2 x, sum_const, hS.1]; simp
  constructor
  · rintro ⟨hA, hmax⟩
    obtain ⟨s, S, hS, sub⟩ := in_fam hn hA
    refine ⟨s, S, hS, ?_⟩
    by_contra ne
    obtain ⟨f, f1, f2⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨sub, ne⟩)
    have := sum_lt_sum_of_subset (f := w) sub f1 f2 (hw f) (fun g _ _ => (hw g).le)
    have := hmax _ (fam_intersecting (s := s) hS.2)
    unfold wt at this; linarith
  · rintro ⟨s, S, hS, rfl⟩
    refine ⟨fam_intersecting hS.2, fun B hB => ?_⟩
    obtain ⟨t, T, hT, sub⟩ := in_fam hn hB
    exact (wt_mono (fun f => (hw f).le) sub).trans (by rw [val t T hT, val s S hS])

/-- **Theorem 5.4**, the value: M(P) = S(P) = g + 3u and every star is optimal. -/
theorem tie_value (hn : 3 ≤ n) (hg : 0 < g) (hu : 0 < u) (h1 : ∀ s, w (.inl s) = g)
    (h2 : ∀ x, w (.inr x) = u) (v : ZMod (2 * n)) :
    Optimal (inc n) w (Realize.star (inc n) v) ∧ wt w (Realize.star (inc n) v) = g + 3 * u := by
  have t := window_triple hn v
  constructor
  · exact (optimal_iff hn hg hu h1 h2 _).2 ⟨_, _, t, star_eq v⟩
  · rw [star_eq, wt_fam, h1, sum_congr rfl fun x _ => h2 x, sum_const, t.1]; simp

open Classical in
/-- **Theorem 5.4**, the counts for n ≥ 4: 4n optimal families, 2n of them stars. -/
theorem tie_count (hn : 4 ≤ n) (hg : 0 < g) (hu : 0 < u) (h1 : ∀ s, w (.inl s) = g)
    (h2 : ∀ x, w (.inr x) = u) :
    (univ.filter fun A => Optimal (inc n) w A).card = 4 * n ∧
    (univ.filter fun A => Optimal (inc n) w A ∧ ∃ v, A = Realize.star (inc n) v).card = 2 * n := by
  have hn3 : 3 ≤ n := by omega
  constructor
  · have : (univ.filter fun A => Optimal (inc n) w A) =
        (univ : Finset (ZMod 2 × ZMod (2 * n))).image fun p => fam p.1 (window p.2) := by
      ext A
      simp only [mem_filter, mem_univ, true_and, mem_image, optimal_iff hn3 hg hu h1 h2, Prod.exists]
      constructor
      · rintro ⟨s, S, hS, rfl⟩
        rcases triple_cases hn3 hS with ⟨c, rfl⟩ | ⟨h, -⟩
        · exact ⟨s, c, rfl⟩
        · omega
      · rintro ⟨s, c, rfl⟩; exact ⟨s, _, window_triple hn3 c, rfl⟩
    rw [this, card_image_of_injective]
    · simp [ZMod.card]; ring
    · rintro ⟨s, c⟩ ⟨t, d⟩ h
      obtain ⟨a, b⟩ := fam_inj h
      exact Prod.ext a (window_inj hn3 b)
  · have : (univ.filter fun A => Optimal (inc n) w A ∧ ∃ v, A = Realize.star (inc n) v) =
        (univ : Finset (ZMod (2 * n))).image fun v => Realize.star (inc n) v := by
      ext A
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · rintro ⟨-, v, rfl⟩; exact ⟨v, rfl⟩
      · rintro ⟨v, rfl⟩; exact ⟨(tie_value hn3 hg hu h1 h2 v).1, v, rfl⟩
    rw [this, card_image_of_injective]
    · simp [ZMod.card]
    · intro c d h
      simp only [star_eq] at h
      exact window_inj hn3 (fam_inj h).2
end tie


/-- six cases checked by listing -/
def pick : ZMod 6 ⊕ ZMod 2 → Finset (ZMod 6)
  | .inl c => {c - 1, c, c + 1}
  | .inr 0 => {0, 2, 4}
  | .inr 1 => {1, 3, 5}
theorem pick_inj : ∀ c d, pick c = pick d → c = d := by decide
theorem pick_alt : ∀ c : ZMod 6, (({c - 2, c, c + 2} : Finset (ZMod 6)) = pick (.inr 0)) ∨
    (({c - 2, c, c + 2} : Finset (ZMod 6)) = pick (.inr 1)) := by decide
theorem pick_card : ∀ c, (pick c).card = 3 := by decide
theorem pick_near : ∀ c, ∀ x ∈ pick c, ∀ y ∈ pick c,
    (y - x = 0 ∨ y - x = 1 ∨ y - x = 2 ∨ y - x = -1 ∨ y - x = -2) := by decide

theorem fam_inj3 : Function.Injective fun p : ZMod 2 × (ZMod 6 ⊕ ZMod 2) => fam (n := 3) p.1 (pick p.2) := by
  rintro ⟨s, c⟩ ⟨t, d⟩ h
  obtain ⟨a, b⟩ := fam_inj (n := 3) h
  exact Prod.ext a (pick_inj c d b)
theorem count3 : (Finset.univ : Finset (ZMod 2 × (ZMod 6 ⊕ ZMod 2))).card = 16 := by decide

open Classical in
/-- **Theorem 5.4**, the counts for n = 3: 16 optimal families, 6 of them stars. -/
theorem tie_count_three {w : ZMod 2 ⊕ ZMod (2 * 3) → ℝ} {g u : ℝ} (hg : 0 < g) (hu : 0 < u)
    (h1 : ∀ s, w (.inl s) = g) (h2 : ∀ x, w (.inr x) = u) :
    (univ.filter fun A => Optimal (inc 3) w A).card = 16 ∧
    (univ.filter fun A => Optimal (inc 3) w A ∧ ∃ v, A = Realize.star (inc 3) v).card = 6 := by
  constructor
  · have : (univ.filter fun A => Optimal (inc 3) w A) =
        univ.image fun p : ZMod 2 × (ZMod 6 ⊕ ZMod 2) => fam (n := 3) p.1 (pick p.2) := by
      ext A
      simp only [mem_filter, mem_univ, true_and, mem_image, optimal_iff le_rfl hg hu h1 h2, Prod.exists]
      constructor
      · rintro ⟨s, S, hS, rfl⟩
        rcases triple_cases le_rfl hS with ⟨c, rfl⟩ | ⟨-, c, rfl⟩
        · exact ⟨s, .inl c, rfl⟩
        · rcases pick_alt c with h | h
          · exact ⟨s, .inr 0, congrArg (fam (n := 3) s) h.symm⟩
          · exact ⟨s, .inr 1, congrArg (fam (n := 3) s) h.symm⟩
      · rintro ⟨s, c, rfl⟩
        refine ⟨s, _, ⟨pick_card c, fun x hx y hy => ?_⟩, rfl⟩
        rcases pick_near c x hx y hy with h | h | h | h | h
        · exact ⟨0, by omega, by omega, by push_cast; exact sub_eq_iff_eq_add'.1 h⟩
        · exact ⟨1, by omega, by omega, by push_cast; exact sub_eq_iff_eq_add'.1 h⟩
        · exact ⟨2, by omega, by omega, by push_cast; exact sub_eq_iff_eq_add'.1 h⟩
        · exact ⟨-1, by omega, by omega, by push_cast; exact sub_eq_iff_eq_add'.1 h⟩
        · exact ⟨-2, by omega, by omega, by push_cast; exact sub_eq_iff_eq_add'.1 h⟩
    rw [this, card_image_of_injective _ fam_inj3, count3]
  · have : (univ.filter fun A => Optimal (inc 3) w A ∧ ∃ v, A = Realize.star (inc 3) v) =
        (univ : Finset (ZMod (2 * 3))).image fun v => Realize.star (inc 3) v := by
      ext A
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · rintro ⟨-, v, rfl⟩; exact ⟨v, rfl⟩
      · rintro ⟨v, rfl⟩; exact ⟨(tie_value le_rfl hg hu h1 h2 v).1, v, rfl⟩
    rw [this, card_image_of_injective]
    · rfl
    · intro c d h
      simp only [star_eq] at h
      exact window_inj le_rfl (fam_inj h).2

/-- **Proposition 5.6**: U-faces weigh u, D-faces weigh d. The gap between the best family and
the best star. (p s is the weight of the base of parity s: 0 is T, 1 is B.) -/
theorem rotation_gap (hn : 4 ≤ n) {w : ZMod 2 ⊕ ZMod (2 * n) → ℝ} (hw : ∀ f, 0 < w f) {u d : ℝ}
    (hx : ∀ x, w (.inr x) = if ZMod.castHom (Dvd.intro n rfl) (ZMod 2) x = 0 then d else u)
    {M S : ℝ} (hM : IsGreatest {x | ∃ A, Intersecting (inc n) A ∧ x = wt w A} M)
    (hS : IsGreatest {x | ∃ v, x = wt w (Realize.star (inc n) v)} S) :
    ((w (.inl 0) - w (.inl 1)) * (u - d) < 0 →
      M - S = min |w (.inl 0) - w (.inl 1)| |u - d| ∧ 0 < M - S) ∧
    (0 ≤ (w (.inl 0) - w (.inl 1)) * (u - d) → M = S) := by
  have hn3 : 3 ≤ n := by omega
  set P := ZMod.castHom (Dvd.intro n rfl : 2 ∣ 2 * n) (ZMod 2) with hP
  have sumw : ∀ c, ∑ x ∈ window c, w (.inr x) = if P c = 0 then 2 * u + d else u + 2 * d := by
    intro c
    have t := (window_triple hn3 c).1
    have ne := card_eq_three.1 t
    have e1 : c - 1 ∉ ({c, c + 1} : Finset (ZMod (2 * n))) := by
      simp only [mem_insert, mem_singleton, not_or]; constructor <;> intro h
      · have := small hn3 (k := 1) (by omega) (by omega) (by push_cast; linear_combination -h); omega
      · have := small hn3 (k := 2) (by omega) (by omega) (by push_cast; linear_combination -h); omega
    have e2 : c ∉ ({c + 1} : Finset (ZMod (2 * n))) := by
      simp only [mem_singleton]; intro h
      have := small hn3 (k := 1) (by omega) (by omega) (by push_cast; linear_combination -h); omega
    rw [window, sum_insert e1, sum_insert e2, sum_singleton, hx, hx, hx]
    rw [map_sub, map_add, map_one]
    have : P c = 0 ∨ P c = 1 := by generalize P c = z; revert z; decide
    rcases this with h | h <;> rw [h]
    · rw [if_neg (by decide), if_pos rfl, if_neg (by decide), if_pos rfl]; ring
    · rw [if_pos (by decide), if_neg (by decide), if_pos (by decide), if_neg (by decide)]; ring
  have p0 : P 0 = 0 := map_zero _
  have p1 : P 1 = 1 := map_one _
  have lam : IsGreatest {x | ∃ S, Triple S ∧ x = ∑ c ∈ S, w (.inr c)} (max (2 * u + d) (u + 2 * d)) := by
    constructor
    · rcases max_choice (2 * u + d) (u + 2 * d) with h | h <;> rw [h]
      · exact ⟨window 0, window_triple hn3 _, by rw [sumw, if_pos p0]⟩
      · exact ⟨window 1, window_triple hn3 _, by rw [sumw, if_neg (by rw [p1]; decide)]⟩
    · rintro _ ⟨S, hS, rfl⟩
      rcases triple_cases hn3 hS with ⟨c, rfl⟩ | ⟨h, -⟩
      · rw [sumw]; split_ifs
        · exact le_max_left _ _
        · exact le_max_right _ _
      · omega
  have eM := hM.unique (max_value hn3 hw lam)
  have st : ∀ v, wt w (Realize.star (inc n) v) = if P v = 0 then w (.inl 0) + (2 * u + d) else w (.inl 1) + (u + 2 * d) := by
    intro v
    rw [star_eq, wt_fam, sumw, ← hP]
    have : P v = 0 ∨ P v = 1 := by generalize P v = z; revert z; decide
    rcases this with h | h <;> rw [h]
    · simp
    · rw [if_neg (by decide), if_neg (by decide)]
  have eS : S = max (w (.inl 0) + (2 * u + d)) (w (.inl 1) + (u + 2 * d)) := by
    refine hS.unique ⟨?_, ?_⟩
    · rcases max_choice (w (.inl 0) + (2 * u + d)) (w (.inl 1) + (u + 2 * d)) with h | h <;> rw [h]
      · exact ⟨0, by rw [st, if_pos p0]⟩
      · exact ⟨1, by rw [st, if_neg (by rw [p1]; decide)]⟩
    · rintro _ ⟨v, rfl⟩
      rw [st]; split_ifs
      · exact le_max_left _ _
      · exact le_max_right _ _
  rw [eM, eS]
  generalize w (.inl 0) = p
  generalize w (.inl 1) = q
  constructor
  · intro h
    rcases lt_or_ge q p with a | a
    · have b : u < d := by nlinarith
      rw [abs_of_pos (by linarith), abs_of_neg (by linarith), max_eq_left a.le, max_eq_right (by linarith)]
      rcases le_total (p - q) (d - u) with c | c
      · rw [max_eq_right (by linarith), min_eq_left (by linarith)]; constructor <;> linarith
      · rw [max_eq_left (by linarith), min_eq_right (by linarith)]; constructor <;> linarith
    · have a' : p < q := lt_of_le_of_ne a (by rintro rfl; simp at h)
      have b : d < u := by nlinarith
      rw [abs_of_neg (by linarith), abs_of_pos (by linarith), max_eq_right a, max_eq_left (by linarith)]
      rcases le_total (q - p) (u - d) with c | c
      · rw [max_eq_left (by linarith), min_eq_left (by linarith)]; constructor <;> linarith
      · rw [max_eq_right (by linarith), min_eq_right (by linarith)]; constructor <;> linarith
  · intro h
    rcases lt_trichotomy q p with a | a | a
    · have b : d ≤ u := by nlinarith
      rw [max_eq_left a.le, max_eq_left (by linarith), max_eq_left (by linarith)]
    · subst a
      rcases le_total d u with b | b
      · rw [max_self, max_eq_left (by linarith), max_eq_left (by linarith)]
      · rw [max_self, max_eq_right (by linarith), max_eq_right (by linarith)]
    · have b : u ≤ d := by nlinarith
      rw [max_eq_right a.le, max_eq_right (by linarith), max_eq_right (by linarith)]
end Antiprisms
