/-
  Weights and optimal families.
-/
import Mathlib
set_option linter.all false
set_option linter.deprecated false

open Finset Filter Topology

namespace Realize

section
variable {F V : Type} [Fintype F] [DecidableEq F] (inc : F → V → Prop)
  [∀ f v, Decidable (inc f v)] (w : F → ℝ)

def Intersecting (A : Finset F) : Prop := ∀ f ∈ A, ∀ g ∈ A, ∃ v, inc f v ∧ inc g v
def wt (A : Finset F) : ℝ := ∑ f ∈ A, w f
def star (v : V) : Finset F := univ.filter fun f => inc f v
def Optimal (A : Finset F) : Prop :=
  Intersecting inc A ∧ ∀ B, Intersecting inc B → wt w B ≤ wt w A
/-- The star at v cannot be enlarged. -/
def Closed (v : V) : Prop := ∀ B, Intersecting inc B → star inc v ⊆ B → B = star inc v

variable {inc w}

theorem star_intersecting (v : V) : Intersecting inc (star inc v) := by
  intro f hf g hg
  exact ⟨v, by simpa [star] using hf, by simpa [star] using hg⟩

theorem wt_mono (hw : ∀ f, 0 ≤ w f) {A B : Finset F} (h : A ⊆ B) : wt w A ≤ wt w B :=
  sum_le_sum_of_subset_of_nonneg h fun f _ _ => hw f

/-- Easy direction of (1): an optimal star cannot be enlarged. -/
theorem closed_of_optimal (hw : ∀ f, 0 < w f) {v : V} (h : Optimal inc w (star inc v)) :
    Closed inc v := by
  intro B hB sub
  by_contra ne
  obtain ⟨f, f1, f2⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨sub, Ne.symm ne⟩)
  have := sum_lt_sum_of_subset (f := w) sub f1 f2 (hw f) (fun g _ _ => (hw g).le)
  have := h.2 B hB
  unfold wt at this; linarith

/-- If the weights tend to β, and the faces outside the intersecting family K together
weigh less in the limit than each single member of J ⊆ K, then in the end every optimal
family contains J. -/
theorem eventually_contains {ι : Type} {l : Filter ι} {W : ι → F → ℝ} {β : F → ℝ}
    (hW : ∀ f, Tendsto (fun i => W i f) l (𝓝 (β f))) (hpos : ∀ᶠ i in l, ∀ f, 0 ≤ W i f)
    {J K : Finset F} (hJK : J ⊆ K) (hK : Intersecting inc K)
    (hβ : ∀ g ∈ J, ∑ f ∈ univ \ K, β f < β g) :
    ∀ᶠ i in l, ∀ A, Optimal inc (W i) A → J ⊆ A := by
  have h1 : ∀ᶠ i in l, ∀ g ∈ J, ∑ f ∈ univ \ K, W i f < W i g := by
    rw [Filter.eventually_all_finset]
    intro g hg
    exact (tendsto_finset_sum _ fun f _ => hW f).eventually_lt (hW g) (hβ g hg)
  filter_upwards [h1, hpos] with i h1 h0 A hA g hg
  by_contra c
  have a1 := hA.2 K hK
  have a2 : wt (W i) A ≤ wt (W i) (univ.erase g) :=
    wt_mono h0 fun f hf => mem_erase.2 ⟨fun e => c (e ▸ hf), mem_univ f⟩
  have a3 : wt (W i) (univ.erase g) + W i g = ∑ f, W i f := sum_erase_add _ _ (mem_univ g)
  have a4 : ∑ f ∈ univ \ K, W i f + wt (W i) K = ∑ f, W i f := sum_sdiff (subset_univ K)
  have := h1 g hg
  linarith

/-- If in the limit all the weight sits on the star at v, with every face of the star
positive, and the star cannot be enlarged, then it ends up as the only optimum. -/
theorem eventually_unique {ι : Type} {l : Filter ι} {W : ι → F → ℝ} {β : F → ℝ}
    (hW : ∀ f, Tendsto (fun i => W i f) l (𝓝 (β f))) (hpos : ∀ᶠ i in l, ∀ f, 0 ≤ W i f)
    {v : V} (hv : Closed inc v) (h1 : ∀ f, inc f v → 0 < β f) (h0 : ∀ f, ¬ inc f v → β f = 0) :
    ∀ᶠ i in l, ∀ A, Optimal inc (W i) A ↔ A = star inc v := by
  have key := eventually_contains (inc := inc) hW hpos (J := star inc v) (K := star inc v)
    subset_rfl (star_intersecting v) (by
      intro g hg
      rw [sum_eq_zero]
      · exact h1 g (by simpa [star] using hg)
      · intro f hf; exact h0 f (by simpa [star] using hf))
  filter_upwards [key] with i hi A
  have uniq : ∀ A, Optimal inc (W i) A → A = star inc v := fun A hA => hv A hA.1 (hi A hA)
  refine ⟨uniq A, ?_⟩
  rintro rfl
  classical
  obtain ⟨B, hB, h⟩ := exists_max_image
    ((univ : Finset (Finset F)).filter fun A => Intersecting inc A) (wt (W i))
    ⟨∅, mem_filter.2 ⟨mem_univ _, fun f h => absurd h (notMem_empty f)⟩⟩
  have oB : Optimal inc (W i) B := ⟨by simpa using hB, fun C hC => h C (by simpa using hC)⟩
  exact uniq B oB ▸ oB

/-- A smallest intersecting family without a common corner has at most four members, if two
different faces share at most two corners. -/
theorem minimal_le_four {K : Finset F}
    (two : ∀ f g, f ≠ g → ∀ S : Finset V, (∀ v ∈ S, inc f v ∧ inc g v) → S.card ≤ 2)
    (hno : ¬ ∃ v, ∀ f ∈ K, inc f v) (hmin : ∀ f ∈ K, ∃ v, ∀ g ∈ K.erase f, inc g v) :
    K.card ≤ 4 := by
  classical
  by_contra c
  push Not at c
  obtain ⟨f, hf⟩ : K.Nonempty := card_pos.1 (by omega)
  haveI : Nonempty V := ⟨(hmin f hf).choose⟩
  choose! x hx using hmin
  obtain ⟨g, hg⟩ : (K.erase f).Nonempty := card_pos.1 (by rw [card_erase_of_mem hf]; omega)
  have hg' := mem_erase.1 hg
  have miss : ∀ y ∈ K, ¬ inc y (x y) := by
    intro y hy h
    exact hno ⟨x y, fun z hz => by
      by_cases e : z = y
      · exact e ▸ h
      · exact hx y hy z (mem_erase.2 ⟨e, hz⟩)⟩
  have inj : Set.InjOn x ((K.erase f).erase g : Finset F) := by
    intro y hy z hz e
    by_contra ne
    have hy' : y ∈ K := (mem_erase.1 (mem_erase.1 (mem_coe.1 hy)).2).2
    have hz' : z ∈ K := (mem_erase.1 (mem_erase.1 (mem_coe.1 hz)).2).2
    exact miss y hy' (e ▸ hx z hz' y (mem_erase.2 ⟨ne, hy'⟩))
  have := two f g hg'.1.symm (((K.erase f).erase g).image x) (by
    intro v hv
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hv
    have y1 := mem_erase.1 hy
    have y2 := mem_erase.1 y1.2
    exact ⟨hx y y2.2 f (mem_erase.2 ⟨y2.1.symm, hf⟩), hx y y2.2 g (mem_erase.2 ⟨y1.1.symm, hg'.2⟩)⟩)
  rw [card_image_of_injOn inj, card_erase_of_mem hg, card_erase_of_mem hf] at this
  omega
end
end Realize
