/-
  Proposition 7.4, the single switch.
-/
import EKR.OctahedronWeights
set_option linter.all false
set_option linter.deprecated false

open Set
namespace Realize.Switch

/-! ### Interval arithmetic with slopes, proved correct -/

/-- bounds l ≤ f ≤ u for the values and a, b for the slopes of a function -/
structure Iv where
  l : ℚ
  u : ℚ
  a : ℚ
  b : ℚ

/-- the bounds hold on [L, U] -/
def Ok (L U : ℚ) (f : ℝ → ℝ) (i : Iv) : Prop :=
  (∀ t ∈ Icc (L:ℝ) U, (i.l:ℝ) ≤ f t ∧ f t ≤ i.u) ∧
  ∀ t ∈ Icc (L:ℝ) U, ∀ t' ∈ Icc (L:ℝ) U, ∃ m : ℝ, (i.a:ℝ) ≤ m ∧ m ≤ i.b ∧ f t' - f t = m * (t' - t)

def lo4 (l u a b : ℚ) : ℚ := min (min (l * a) (l * b)) (min (u * a) (u * b))
def hi4 (l u a b : ℚ) : ℚ := max (max (l * a) (l * b)) (max (u * a) (u * b))

theorem mul4 {l u a b : ℚ} {x y : ℝ} (h1 : (l:ℝ) ≤ x) (h2 : x ≤ u) (h3 : (a:ℝ) ≤ y) (h4 : y ≤ b) :
    (lo4 l u a b : ℝ) ≤ x * y ∧ x * y ≤ hi4 l u a b := by
  unfold lo4 hi4
  push_cast
  have e1 : ∀ z : ℝ, min ((z * a)) (z * b) ≤ z * y ∧ z * y ≤ max (z * a) (z * b) := by
    intro z
    rcases le_total 0 z with h | h
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left h3 h), (mul_le_mul_of_nonneg_left h4 h).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left h4 h), (mul_le_mul_of_nonpos_left h3 h).trans (le_max_left _ _)⟩
  have e2 : min ((l:ℝ) * y) (u * y) ≤ x * y ∧ x * y ≤ max ((l:ℝ) * y) (u * y) := by
    rcases le_total 0 y with h | h
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right h1 h), (mul_le_mul_of_nonneg_right h2 h).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right h2 h), (mul_le_mul_of_nonpos_right h1 h).trans (le_max_left _ _)⟩
  exact ⟨(min_le_min (e1 l).1 (e1 u).1).trans e2.1, e2.2.trans (max_le_max (e1 l).2 (e1 u).2)⟩

def Iv.add (i j : Iv) : Iv := ⟨i.l + j.l, i.u + j.u, i.a + j.a, i.b + j.b⟩
def Iv.mul (i j : Iv) : Iv := ⟨lo4 i.l i.u j.l j.u, hi4 i.l i.u j.l j.u,
  lo4 i.a i.b j.l j.u + lo4 i.l i.u j.a j.b, hi4 i.a i.b j.l j.u + hi4 i.l i.u j.a j.b⟩
def Iv.neg (i : Iv) : Iv := ⟨-i.u, -i.l, -i.b, -i.a⟩
def Iv.con (c : ℚ) : Iv := ⟨c, c, 0, 0⟩
def Iv.var (L U : ℚ) : Iv := ⟨L, U, 1, 1⟩
def Iv.root (p q L U lo hi : ℚ) : Iv := ⟨lo, hi, (2 * p * L + q) / (2 * hi), (2 * p * U + q) / (2 * lo)⟩

variable {L U : ℚ} {f g : ℝ → ℝ} {i j : Iv}

theorem Ok.add (hf : Ok L U f i) (hg : Ok L U g j) : Ok L U (fun t => f t + g t) (i.add j) := by
  constructor
  · intro t ht
    have a := hf.1 t ht; have b := hg.1 t ht
    simp only [Iv.add]; push_cast; constructor <;> linarith
  · intro t ht t' ht'
    obtain ⟨m, a, b, e⟩ := hf.2 t ht t' ht'
    obtain ⟨n, c, d, e'⟩ := hg.2 t ht t' ht'
    refine ⟨m + n, ?_, ?_, by linear_combination e + e'⟩ <;> simp only [Iv.add] <;> push_cast <;> linarith

theorem Ok.mul (hf : Ok L U f i) (hg : Ok L U g j) : Ok L U (fun t => f t * g t) (i.mul j) := by
  constructor
  · intro t ht
    exact mul4 (hf.1 t ht).1 (hf.1 t ht).2 (hg.1 t ht).1 (hg.1 t ht).2
  · intro t ht t' ht'
    obtain ⟨m, a, b, e⟩ := hf.2 t ht t' ht'
    obtain ⟨n, c, d, e'⟩ := hg.2 t ht t' ht'
    have x := mul4 a b (hg.1 t' ht').1 (hg.1 t' ht').2
    have y := mul4 (hf.1 t ht).1 (hf.1 t ht).2 c d
    refine ⟨m * g t' + f t * n, ?_, ?_, by linear_combination g t' * e + f t * e'⟩ <;>
      simp only [Iv.mul] <;> push_cast <;> linarith [x.1, x.2, y.1, y.2]

theorem Ok.neg (hf : Ok L U f i) : Ok L U (fun t => - f t) i.neg := by
  constructor
  · intro t ht
    have a := hf.1 t ht
    simp only [Iv.neg]; push_cast; constructor <;> linarith
  · intro t ht t' ht'
    obtain ⟨m, a, b, e⟩ := hf.2 t ht t' ht'
    refine ⟨-m, ?_, ?_, by linear_combination -e⟩ <;> simp only [Iv.neg] <;> push_cast <;> linarith

theorem Ok.con (c : ℚ) : Ok L U (fun _ => (c:ℝ)) (Iv.con c) :=
  ⟨fun _ _ => ⟨le_rfl, le_rfl⟩, fun _ _ _ _ => ⟨0, by simp [Iv.con], by simp [Iv.con], by simp⟩⟩
theorem Ok.var : Ok L U (fun t => t) (Iv.var L U) :=
  ⟨fun _ ht => ht, fun _ _ _ _ => ⟨1, by simp [Iv.var], by simp [Iv.var], by ring⟩⟩

/-- a quadratic polynomial with rational coefficients -/
def quad (c : ℚ × ℚ × ℚ) (t : ℝ) : ℝ := (c.1 * t + c.2.1) * t + c.2.2
def Iv.quad (c : ℚ × ℚ × ℚ) (L U : ℚ) : Iv :=
  ((((Iv.con c.1).mul (Iv.var L U)).add (Iv.con c.2.1)).mul (Iv.var L U)).add (Iv.con c.2.2)
theorem Ok.quad (c : ℚ × ℚ × ℚ) : Ok L U (quad c) (Iv.quad c L U) :=
  ((((Ok.con c.1).mul Ok.var).add (Ok.con c.2.1)).mul Ok.var).add (Ok.con c.2.2)

/-- what has to be checked for a square root on [L, U] -/
def rootOk (c : ℚ × ℚ × ℚ) (L U lo hi : ℚ) : Bool :=
  decide (0 < lo ∧ 0 < hi ∧ 0 ≤ c.1 ∧ 0 ≤ 2 * c.1 * L + c.2.1 ∧ lo ^ 2 ≤ (c.1 * L + c.2.1) * L + c.2.2 ∧
    (c.1 * U + c.2.1) * U + c.2.2 ≤ hi ^ 2)

theorem Ok.root {c : ℚ × ℚ × ℚ} {lo hi : ℚ} (h : rootOk c L U lo hi = true) :
    Ok L U (fun t => √(Switch.quad c t)) (Iv.root c.1 c.2.1 L U lo hi) := by
  obtain ⟨p, q, r⟩ := c
  simp only [rootOk, decide_eq_true_eq] at h
  obtain ⟨h1, h1', h2, h3, h4, h5⟩ := h
  have h1 : (0:ℝ) < lo := by exact_mod_cast h1
  have h1' : (0:ℝ) < hi := by exact_mod_cast h1'
  have h2 : (0:ℝ) ≤ p := by exact_mod_cast h2
  have h3 : (0:ℝ) ≤ 2 * p * L + q := by exact_mod_cast h3
  have h4 : (lo:ℝ) ^ 2 ≤ (p * L + q) * L + r := by exact_mod_cast h4
  have h5 : ((p:ℝ) * U + q) * U + r ≤ hi ^ 2 := by exact_mod_cast h5
  have val : ∀ t ∈ Icc (L:ℝ) U, (lo:ℝ) ≤ √(Switch.quad (p, q, r) t) ∧ √(Switch.quad (p, q, r) t) ≤ hi := by
    rintro t ⟨t1, t2⟩
    have k1 : (p:ℝ) * L ≤ p * t := mul_le_mul_of_nonneg_left t1 h2
    have k2 : (p:ℝ) * t ≤ p * U := mul_le_mul_of_nonneg_left t2 h2
    constructor
    · refine Real.le_sqrt_of_sq_le (h4.trans ?_)
      have := mul_nonneg (by linarith : (0:ℝ) ≤ p * (t + L) + q) (sub_nonneg.2 t1)
      simp only [Switch.quad]; nlinarith
    · refine Real.sqrt_le_iff.2 ⟨h1'.le, le_trans ?_ h5⟩
      have := mul_nonneg (by linarith : (0:ℝ) ≤ p * (t + U) + q) (sub_nonneg.2 t2)
      simp only [Switch.quad]; nlinarith
  refine ⟨val, fun t ht t' ht' => ?_⟩
  have a := val t ht; have b := val t' ht'
  have s : 0 < √(Switch.quad (p, q, r) t') + √(Switch.quad (p, q, r) t) := by linarith
  have q0 : ∀ x, (lo:ℝ) ≤ √(Switch.quad (p, q, r) x) → 0 ≤ Switch.quad (p, q, r) x := by
    intro x hx; by_contra c; push Not at c
    rw [Real.sqrt_eq_zero_of_nonpos c.le] at hx; linarith
  have e1 := Real.sq_sqrt (q0 t a.1)
  have e2 := Real.sq_sqrt (q0 t' b.1)
  have k1 : (p:ℝ) * L ≤ p * t := mul_le_mul_of_nonneg_left ht.1 h2
  have k2 : (p:ℝ) * t ≤ p * U := mul_le_mul_of_nonneg_left ht.2 h2
  have k3 : (p:ℝ) * L ≤ p * t' := mul_le_mul_of_nonneg_left ht'.1 h2
  have k4 : (p:ℝ) * t' ≤ p * U := mul_le_mul_of_nonneg_left ht'.2 h2
  refine ⟨(p * (t' + t) + q) / (√(Switch.quad (p, q, r) t') + √(Switch.quad (p, q, r) t)), ?_, ?_, ?_⟩
  · simp only [Iv.root]; push_cast
    exact div_le_div₀ (by linarith) (by linarith) s (by linarith)
  · simp only [Iv.root]; push_cast
    exact div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)
  · rw [div_mul_eq_mul_div, eq_div_iff s.ne']
    have : (√(Switch.quad (p, q, r) t') - √(Switch.quad (p, q, r) t)) * (√(Switch.quad (p, q, r) t') + √(Switch.quad (p, q, r) t)) =
        Switch.quad (p, q, r) t' - Switch.quad (p, q, r) t := by linear_combination e2 - e1
    rw [this]; simp only [Switch.quad]; ring

/-! ### The functions N and D for a face of P(3,t,t), all lengths multiplied by 4 -/

/-- squared lengths of the four kinds of vectors from the centroid to a corner -/
def G : Fin 4 → ℚ × ℚ × ℚ := ![(2, -4, 102), (2, -4, 38), (10, 4, 6), (2, 4, 14)]

/-- N, the kinds of the three corners, and the three inner products -/
structure FaceData where
  n : ℚ × ℚ × ℚ
  k : Fin 3 → Fin 4
  d : Fin 3 → ℚ × ℚ × ℚ

noncomputable def S (k : Fin 4) (t : ℝ) : ℝ := √(quad (G k) t)
noncomputable def DD (F : FaceData) (t : ℝ) : ℝ :=
  S (F.k 0) t * S (F.k 1) t * S (F.k 2) t + quad (F.d 0) t * S (F.k 2) t + quad (F.d 1) t * S (F.k 0) t +
    quad (F.d 2) t * S (F.k 1) t
/-- positive exactly when the first face is heavier -/
noncomputable def hh (A B : FaceData) (t : ℝ) : ℝ := quad A.n t * DD B t + -(quad B.n t * DD A t)

/-- an interval [L, U] with bounds for the four roots -/
structure Box where
  L : ℚ
  U : ℚ
  lo : Fin 4 → ℚ
  hi : Fin 4 → ℚ

def Box.root (x : Box) (k : Fin 4) : Iv := Iv.root (G k).1 (G k).2.1 x.L x.U (x.lo k) (x.hi k)
def Box.ok (x : Box) : Bool := rootOk (G 0) x.L x.U (x.lo 0) (x.hi 0) && rootOk (G 1) x.L x.U (x.lo 1) (x.hi 1) &&
  rootOk (G 2) x.L x.U (x.lo 2) (x.hi 2) && rootOk (G 3) x.L x.U (x.lo 3) (x.hi 3)
def Box.D (x : Box) (F : FaceData) : Iv :=
  ((((x.root (F.k 0)).mul (x.root (F.k 1))).mul (x.root (F.k 2))).add ((Iv.quad (F.d 0) x.L x.U).mul (x.root (F.k 2)))).add
    ((Iv.quad (F.d 1) x.L x.U).mul (x.root (F.k 0))) |>.add ((Iv.quad (F.d 2) x.L x.U).mul (x.root (F.k 1)))
def Box.h (x : Box) (A B : FaceData) : Iv :=
  ((Iv.quad A.n x.L x.U).mul (x.D B)).add ((Iv.quad B.n x.L x.U).mul (x.D A)).neg

theorem Box.sound {x : Box} (hx : x.ok = true) (A B : FaceData) : Ok x.L x.U (hh A B) (x.h A B) := by
  simp only [Box.ok, Bool.and_eq_true] at hx
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hx
  have r : ∀ k, Ok x.L x.U (S k) (x.root k) := by
    intro k; fin_cases k
    · exact Ok.root h0
    · exact Ok.root h1
    · exact Ok.root h2
    · exact Ok.root h3
  have D : ∀ F, Ok x.L x.U (DD F) (x.D F) := fun F =>
    (((((r _).mul (r _)).mul (r _)).add ((Ok.quad _).mul (r _))).add ((Ok.quad _).mul (r _))).add ((Ok.quad _).mul (r _))
  exact ((Ok.quad _).mul (D B)).add ((Ok.quad _).mul (D A)).neg

/-- the boxes follow each other from P to Q -/
def chain : ℚ → ℚ → List Box → Bool
  | P, Q, [] => decide (Q ≤ P)
  | P, Q, x :: r => decide (x.L ≤ P) && chain x.U Q r

def posAll (A B : FaceData) (P Q : ℚ) (l : List Box) : Bool :=
  chain P Q l && l.all fun x => x.ok && decide (0 < (x.h A B).l)
def negAll (A B : FaceData) (P Q : ℚ) (l : List Box) : Bool :=
  chain P Q l && l.all fun x => x.ok && decide ((x.h A B).u < 0)

theorem cover : ∀ (l : List Box) (P Q : ℚ), chain P Q l = true → ∀ t : ℝ, (P:ℝ) ≤ t → t < Q →
    ∃ x ∈ l, t ∈ Icc (x.L:ℝ) x.U := by
  intro l
  induction l with
  | nil =>
    intro P Q h t h1 h2
    simp only [chain, decide_eq_true_eq] at h
    have : (Q:ℝ) ≤ P := by exact_mod_cast h
    linarith
  | cons x r ih =>
    intro P Q h t h1 h2
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at h
    have : (x.L:ℝ) ≤ P := by exact_mod_cast h.1
    rcases le_total t x.U with c | c
    · exact ⟨x, by simp, by linarith, c⟩
    · obtain ⟨y, hy, k⟩ := ih _ _ h.2 t c h2
      exact ⟨y, by simp [hy], k⟩

theorem posAll_sound {A B : FaceData} {P Q : ℚ} {l : List Box} (h : posAll A B P Q l = true) {t : ℝ}
    (h1 : (P:ℝ) ≤ t) (h2 : t < Q) : 0 < hh A B t := by
  simp only [posAll, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨x, hx, k⟩ := cover l P Q h.1 t h1 h2
  obtain ⟨o, p⟩ := h.2 x hx
  have := ((Box.sound o A B).1 t k).1
  have p' : (0:ℝ) < (x.h A B).l := by exact_mod_cast p
  linarith
theorem negAll_sound {A B : FaceData} {P Q : ℚ} {l : List Box} (h : negAll A B P Q l = true) {t : ℝ}
    (h1 : (P:ℝ) ≤ t) (h2 : t < Q) : hh A B t < 0 := by
  simp only [negAll, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨x, hx, k⟩ := cover l P Q h.1 t h1 h2
  obtain ⟨o, p⟩ := h.2 x hx
  have := ((Box.sound o A B).1 t k).2
  have p' : ((x.h A B).u:ℝ) < 0 := by exact_mod_cast p
  linarith

def ppp : FaceData := ⟨(64, 96, 0), ![0, 2, 2], ![(-2, 0, -18), (-6, 4, 6), (-2, 0, -18)]⟩
def mmm : FaceData := ⟨(0, 32, 64), ![1, 3, 3], ![(2, 0, 10), (2, 4, -2), (2, 0, 10)]⟩
def ppm : FaceData := ⟨(48, 64, 48), ![0, 2, 3], ![(-2, 0, -18), (-2, 4, 2), (2, 0, -22)]⟩
def mmp : FaceData := ⟨(16, 64, 16), ![1, 3, 2], ![(2, 0, 10), (-2, 4, 2), (-2, 0, 14)]⟩
def pmm : FaceData := ⟨(0, 96, 64), ![0, 3, 3], ![(2, 0, -22), (2, 4, -2), (2, 0, -22)]⟩
def mpp : FaceData := ⟨(64, 32, 0), ![1, 2, 2], ![(-2, 0, 14), (-6, 4, 6), (-2, 0, 14)]⟩

/-! ### The boxes. Lean checks them; where they come from does not matter. -/

def boxes1 : List Box := [
  ⟨1, 3/2, ![10, 6, 44721/10000, 44721/10000], ![401/40, 3776/625, 58737/10000, 24749/5000]⟩,
  ⟨3/2, 2, ![100249/10000, 12083/2000, 3671/625, 49497/10000], ![25249/2500, 12329/2000, 14697/2000, 54773/10000]⟩,
  ⟨2, 3, ![20199/2000, 15411/2500, 18371/2500, 13693/2500], ![25981/2500, 66333/10000, 25981/2500, 66333/10000]⟩]
def boxes2 : List Box := [
  ⟨1, 3/2, ![10, 6, 44721/10000, 44721/10000], ![401/40, 3776/625, 58737/10000, 24749/5000]⟩,
  ⟨3/2, 2, ![100249/10000, 12083/2000, 3671/625, 49497/10000], ![25249/2500, 12329/2000, 14697/2000, 54773/10000]⟩,
  ⟨2, 5/2, ![20199/2000, 15411/2500, 18371/2500, 13693/2500], ![51113/5000, 1591/250, 88601/10000, 3776/625]⟩,
  ⟨5/2, 3, ![4089/400, 63639/10000, 443/50, 12083/2000], ![25981/2500, 66333/10000, 25981/2500, 66333/10000]⟩]
def boxes3 : List Box := [
  ⟨1, 249/200, ![10, 6, 44721/10000, 44721/10000], ![100061/10000, 601/100, 51459/10000, 4699/1000]⟩,
  ⟨249/200, 149/100, ![5003/500, 60099/10000, 25729/5000, 46989/10000], ![1253/125, 60399/10000, 3653/625, 49397/10000]⟩,
  ⟨149/100, 347/200, ![100239/10000, 30199/5000, 58447/10000, 12349/2500], ![100539/10000, 30447/5000, 65607/10000, 12981/2500]⟩,
  ⟨347/200, 743/400, ![50269/5000, 60893/10000, 32803/5000, 51923/10000], ![100733/10000, 30607/5000, 34617/5000, 53227/10000]⟩,
  ⟨743/400, 307/160, ![25183/2500, 61213/10000, 69233/10000, 26613/5000], ![100841/10000, 61391/10000, 35529/5000, 3368/625]⟩,
  ⟨307/160, 3119/1600, ![2521/250, 6139/1000, 71057/10000, 53887/10000], ![50449/5000, 15371/2500, 71971/10000, 2711/500]⟩,
  ⟨3119/1600, 6287/3200, ![100897/10000, 61483/10000, 7197/1000, 54219/10000], ![100927/10000, 15383/2500, 72429/10000, 54387/10000]⟩,
  ⟨6287/3200, 12623/6400, ![50463/5000, 61531/10000, 18107/2500, 27193/5000], ![50471/5000, 15389/2500, 36329/5000, 5447/1000]⟩,
  ⟨12623/6400, 99/50, ![100941/10000, 12311/2000, 72657/10000, 54469/10000], ![25239/2500, 3079/500, 72887/10000, 27277/5000]⟩]
def boxes4 : List Box := [
  ⟨2, 257/128, ![20199/2000, 15411/2500, 18371/2500, 13693/2500], ![101011/10000, 6167/1000, 73719/10000, 27429/5000]⟩,
  ⟨257/128, 129/64, ![10101/1000, 61669/10000, 36859/5000, 54857/10000], ![101027/10000, 3856/625, 73953/10000, 3434/625]⟩,
  ⟨129/64, 65/32, ![50513/5000, 12339/2000, 4622/625, 54943/10000], ![50529/5000, 15437/2500, 74421/10000, 13779/2500]⟩,
  ⟨65/32, 33/16, ![101057/10000, 61747/10000, 3721/500, 11023/2000], ![101123/10000, 61853/10000, 75359/10000, 2773/500]⟩,
  ⟨33/16, 17/8, ![50561/5000, 15463/2500, 37679/5000, 55459/10000], ![50629/5000, 31037/5000, 38619/5000, 56153/10000]⟩,
  ⟨17/8, 9/4, ![101257/10000, 62073/10000, 77237/10000, 7019/1250], ![101551/10000, 1251/200, 8101/1000, 11511/2000]⟩,
  ⟨9/4, 5/2, ![2031/200, 62549/10000, 81009/10000, 28777/5000], ![51113/5000, 1591/250, 88601/10000, 3776/625]⟩,
  ⟨5/2, 3, ![4089/400, 63639/10000, 443/50, 12083/2000], ![25981/2500, 66333/10000, 25981/2500, 66333/10000]⟩]
def middle : Box := ⟨99/50, 2, ![20191/2000, 61579/10000, 36443/5000, 54553/10000], ![25249/2500, 12329/2000, 14697/2000, 54773/10000]⟩
def left : Box := ⟨199115767/100000000, 199115767/100000000, ![6311100929537759/625000000000000, 6161557193891789/1000000000000000, 14644004827641691/2000000000000000, 54675450079171417/10000000000000000], ![20195522974520829/2000000000000000, 61615571938917891/10000000000000000, 9152503017276057/1250000000000000, 27337725039585709/5000000000000000]⟩
def right : Box := ⟨24889471/12500000, 24889471/12500000, ![5048880744611769/500000000000000, 61615571971090201/10000000000000000, 4576251527341567/625000000000000, 10935090037717287/2000000000000000], ![100977614892235381/10000000000000000, 30807785985545101/5000000000000000, 73220024437465073/10000000000000000, 13668862547146609/2500000000000000]⟩

theorem check1 : posAll ppp mmm 1 3 boxes1 = true := by decide +kernel
theorem check2 : posAll ppm mmp 1 3 boxes2 = true := by decide +kernel
theorem check3 : posAll pmm mpp 1 (99/50) boxes3 = true := by decide +kernel
theorem check4 : negAll pmm mpp 2 3 boxes4 = true := by decide +kernel
theorem check5 : (middle.ok && decide (middle.L = 99/50 ∧ middle.U = 2 ∧ (middle.h pmm mpp).b < 0)) = true := by decide +kernel
theorem check6 : (left.ok && decide (left.L = 199115767/100000000 ∧ left.U = left.L ∧ 0 < (left.h pmm mpp).l)) = true := by decide +kernel
theorem check7 : (right.ok && decide (right.L = 199115768/100000000 ∧ right.U = right.L ∧ (right.h pmm mpp).u < 0)) = true := by decide +kernel

theorem hh_cont (A B : FaceData) : Continuous (hh A B) := by
  have q : ∀ c, Continuous (quad c) := fun c => by unfold quad; fun_prop
  have s : ∀ k, Continuous (S k) := fun k => (q _).sqrt
  have d : ∀ F, Continuous (DD F) := fun F =>
    ((((s _).mul (s _)).mul (s _)).add ((q _).mul (s _))).add ((q _).mul (s _)) |>.add ((q _).mul (s _))
  exact ((q _).mul (d B)).add ((q _).mul (d A)).neg

/-- on [1.98, 2] the function strictly decreases -/
theorem decr {t t' : ℝ} (h1 : 99/50 ≤ t) (h2 : t < t') (h3 : t' ≤ 2) : hh pmm mpp t' < hh pmm mpp t := by
  have c := check5
  simp only [Bool.and_eq_true, decide_eq_true_eq] at c
  obtain ⟨o, e1, e2, e3⟩ := c
  have L : (middle.L:ℝ) = 99/50 := by rw [e1]; norm_num
  have U : (middle.U:ℝ) = 2 := by rw [e2]; norm_num
  obtain ⟨m, -, b, e⟩ := (Box.sound o pmm mpp).2 t ⟨by rw [L]; exact h1, by rw [U]; linarith⟩ t'
    ⟨by rw [L]; linarith, by rw [U]; exact h3⟩
  have : ((middle.h pmm mpp).b:ℝ) < 0 := by exact_mod_cast e3
  have := mul_neg_of_neg_of_pos (by linarith : m < 0) (sub_pos.2 h2)
  linarith

theorem at_left : 0 < hh pmm mpp (199115767/100000000) := by
  have c := check6
  simp only [Bool.and_eq_true, decide_eq_true_eq] at c
  obtain ⟨o, e1, e2, e3⟩ := c
  have L : (left.L:ℝ) = 199115767/100000000 := by rw [e1]; norm_num
  have := ((Box.sound o pmm mpp).1 (199115767/100000000) ⟨L.le, by rw [e2, L]⟩).1
  have : (0:ℝ) < (left.h pmm mpp).l := by exact_mod_cast e3
  linarith
theorem at_right : hh pmm mpp (199115768/100000000) < 0 := by
  have c := check7
  simp only [Bool.and_eq_true, decide_eq_true_eq] at c
  obtain ⟨o, e1, e2, e3⟩ := c
  have L : (right.L:ℝ) = 199115768/100000000 := by rw [e1]; norm_num
  have := ((Box.sound o pmm mpp).1 (199115768/100000000) ⟨L.le, by rw [e2, L]⟩).2
  have : ((right.h pmm mpp).u:ℝ) < 0 := by exact_mod_cast e3
  linarith

/-- the sign of h on [1, 3] changes exactly once -/
theorem one_zero : ∃ s : ℝ, 199115767/100000000 < s ∧ s < 199115768/100000000 ∧
    (∀ t, 1 ≤ t → t < s → 0 < hh pmm mpp t) ∧ hh pmm mpp s = 0 ∧ ∀ t, s < t → t ≤ 3 → hh pmm mpp t < 0 := by
  have three : hh pmm mpp 3 < 0 := by
    have hq : ∀ x : ℝ, quad (0, 96, 64) x = 96 * x + 64 := fun x => by simp [quad]
    have k : ∃ x ∈ boxes4, (3:ℝ) ∈ Icc (x.L:ℝ) x.U := by
      have : boxes4.any (fun x => decide (x.L ≤ 3 ∧ 3 ≤ x.U)) = true := by decide +kernel
      obtain ⟨x, hx, h⟩ := List.any_eq_true.1 this
      simp only [decide_eq_true_eq] at h
      exact ⟨x, hx, by exact_mod_cast h.1, by exact_mod_cast h.2⟩
    obtain ⟨x, hx, m⟩ := k
    have h := check4
    simp only [negAll, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨o, p⟩ := h.2 x hx
    have := ((Box.sound o pmm mpp).1 3 m).2
    have p' : ((x.h pmm mpp).u:ℝ) < 0 := by exact_mod_cast p
    linarith
  obtain ⟨s, ⟨s1, s2⟩, hs⟩ := intermediate_value_Icc' (by norm_num : (199115767/100000000:ℝ) ≤ 199115768/100000000)
    (hh_cont pmm mpp).continuousOn ⟨at_right.le, at_left.le⟩
  have s1' : 199115767/100000000 < s := lt_of_le_of_ne s1 fun e => by
    rw [← e] at hs; have := at_left; linarith
  have s2' : s < 199115768/100000000 := lt_of_le_of_ne s2 fun e => by
    rw [e] at hs; have := at_right; linarith
  refine ⟨s, s1', s2', fun t t1 t2 => ?_, hs, fun t t1 t2 => ?_⟩
  · rcases lt_or_ge t (99/50) with c | c
    · exact posAll_sound check3 (by push_cast; exact t1) (by push_cast; exact c)
    · rw [← hs]; exact decr c t2 (by linarith)
  · rcases lt_or_ge t 2 with c | c
    · rw [← hs]; exact decr (by linarith) t1 c.le
    · rcases t2.eq_or_lt with rfl | d
      · exact three
      · exact negAll_sound check4 (by push_cast; exact c) (by push_cast; exact d)

/-! ### Back to the solid angles -/

/-- comparing two angles in (0, π) by a cross product -/
theorem arg_cmp {x y x' y' : ℝ} (hy : 0 < y) (hy' : 0 < y') :
    (Complex.arg ⟨x', y'⟩ < Complex.arg ⟨x, y⟩ ↔ 0 < y * x' - y' * x) := by
  set z : ℂ := ⟨x, y⟩ with hz
  set z' : ℂ := ⟨x', y'⟩ with hz'
  have nz : z ≠ 0 := fun h => by have := congrArg Complex.im h; simp [hz] at this; linarith
  have nz' : z' ≠ 0 := fun h => by have := congrArg Complex.im h; simp [hz'] at this; linarith
  have p : 0 < ‖z‖ := norm_pos_iff.2 nz
  have p' : 0 < ‖z'‖ := norm_pos_iff.2 nz'
  have b1 := Solids.arg_pos (x := x) hy
  have b2 := Solids.arg_pos (x := x') hy'
  have c1 := Complex.arg_le_pi z
  have c2 := Complex.arg_le_pi z'
  have s : Real.sin (Complex.arg z - Complex.arg z') = (y * x' - y' * x) / (‖z‖ * ‖z'‖) := by
    rw [Real.sin_sub, Complex.sin_arg, Complex.cos_arg nz', Complex.cos_arg nz, Complex.sin_arg]
    simp only [hz, hz']; field_simp
  have pp : 0 < ‖z‖ * ‖z'‖ := mul_pos p p'
  constructor
  · intro h
    have := Real.sin_pos_of_pos_of_lt_pi (x := z.arg - z'.arg) (by linarith) (by linarith)
    rw [s] at this
    exact (div_pos_iff_of_pos_right pp).1 this
  · intro h
    by_contra c; push Not at c
    have := Real.sin_nonneg_of_nonneg_of_le_pi (x := z'.arg - z.arg) (by linarith) (by linarith)
    rw [← neg_sub, Real.sin_neg, s] at this
    have := div_pos h pp; linarith

theorem lens (t : ℝ) (f : Fin 3 → Bool) (i : Fin 3) (k : Fin 4)
    (h : Solids.dot (Solids.vec ![3, t, t] f i) (Solids.vec ![3, t, t] f i) = quad (G k) t / 16) :
    Solids.len (Solids.vec ![3, t, t] f i) = S k t / 4 := by
  rw [Solids.len, h, S, Real.sqrt_div' _ (by norm_num)]
  congr 1
  rw [show (16:ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- the data of a face are the N and D of the formula, up to the factor 64 -/
theorem data (t : ℝ) (ht : 0 < t) :
    (Solids.N ![3, t, t] ![true, true, true] = quad ppp.n t / 64 ∧ Solids.D ![3, t, t] ![true, true, true] = DD ppp t / 64) ∧
    (Solids.N ![3, t, t] ![false, false, false] = quad mmm.n t / 64 ∧ Solids.D ![3, t, t] ![false, false, false] = DD mmm t / 64) ∧
    (Solids.N ![3, t, t] ![true, true, false] = quad ppm.n t / 64 ∧ Solids.D ![3, t, t] ![true, true, false] = DD ppm t / 64) ∧
    (Solids.N ![3, t, t] ![false, false, true] = quad mmp.n t / 64 ∧ Solids.D ![3, t, t] ![false, false, true] = DD mmp t / 64) ∧
    (Solids.N ![3, t, t] ![true, false, false] = quad pmm.n t / 64 ∧ Solids.D ![3, t, t] ![true, false, false] = DD pmm t / 64) ∧
    (Solids.N ![3, t, t] ![false, true, true] = quad mpp.n t / 64 ∧ Solids.D ![3, t, t] ![false, true, true] = DD mpp t / 64) := by
  have key : ∀ (f : Fin 3 → Bool) (F : FaceData),
      |Matrix.det (Matrix.of (Solids.vec ![3, t, t] f))| = quad F.n t / 64 →
      (∀ i, Solids.dot (Solids.vec ![3, t, t] f i) (Solids.vec ![3, t, t] f i) = quad (G (F.k i)) t / 16) →
      Solids.dot (Solids.vec ![3, t, t] f 0) (Solids.vec ![3, t, t] f 1) = quad (F.d 0) t / 16 →
      Solids.dot (Solids.vec ![3, t, t] f 1) (Solids.vec ![3, t, t] f 2) = quad (F.d 1) t / 16 →
      Solids.dot (Solids.vec ![3, t, t] f 2) (Solids.vec ![3, t, t] f 0) = quad (F.d 2) t / 16 →
      Solids.N ![3, t, t] f = quad F.n t / 64 ∧ Solids.D ![3, t, t] f = DD F t / 64 := by
    intro f F h1 h2 h3 h4 h5
    refine ⟨h1, ?_⟩
    rw [Solids.D, lens t f 0 _ (h2 0), lens t f 1 _ (h2 1), lens t f 2 _ (h2 2), h3, h4, h5, DD]; ring
  have t2 := mul_pos ht ht
  refine ⟨key _ _ ?_ ?_ ?_ ?_ ?_, key _ _ ?_ ?_ ?_ ?_ ?_, key _ _ ?_ ?_ ?_ ?_ ?_, key _ _ ?_ ?_ ?_ ?_ ?_,
    key _ _ ?_ ?_ ?_ ?_ ?_, key _ _ ?_ ?_ ?_ ?_ ?_⟩ <;>
    first
      | (intro i; fin_cases i <;>
          simp [Solids.dot, Solids.vec, Solids.pos, Solids.centroid, quad, G, ppp, mmm, ppm, mmp, pmm, mpp] <;> ring)
      | (rw [Matrix.det_fin_three]
         simp [Solids.vec, Solids.pos, Solids.centroid, quad, ppp, mmm, ppm, mmp, pmm, mpp]
         first
           | (rw [abs_of_pos (by nlinarith)]; ring)
           | (rw [abs_of_neg (by nlinarith)]; ring))
      | (simp [Solids.dot, Solids.vec, Solids.pos, Solids.centroid, quad, ppp, mmm, ppm, mmp, pmm, mpp]; ring)

theorem cmp {t : ℝ} {f g : Fin 3 → Bool} {A B : FaceData} (hf : Solids.N ![3, t, t] f = quad A.n t / 64 ∧ Solids.D ![3, t, t] f = DD A t / 64)
    (hg : Solids.N ![3, t, t] g = quad B.n t / 64 ∧ Solids.D ![3, t, t] g = DD B t / 64)
    (pA : 0 < quad A.n t) (pB : 0 < quad B.n t) :
    Solids.weight ![3, t, t] g < Solids.weight ![3, t, t] f ↔ 0 < hh A B t := by
  have pp := Real.pi_pos
  rw [Solids.weight, Solids.weight, div_lt_div_iff_of_pos_right (by positivity), mul_lt_mul_iff_right₀ (by norm_num),
    hf.1, hf.2, hg.1, hg.2, arg_cmp (by positivity) (by positivity), hh]
  constructor <;> intro h <;> linarith

/-- the reflection that swaps the last two axes -/
theorem swap_weight (t : ℝ) (x y z : Bool) : Solids.weight ![3, t, t] ![x, y, z] = Solids.weight ![3, t, t] ![x, z, y] := by
  have N1 : Solids.N ![3, t, t] ![x, y, z] = Solids.N ![3, t, t] ![x, z, y] := by
    unfold Solids.N
    rw [Matrix.det_fin_three, Matrix.det_fin_three]
    congr 1
    cases x <;> cases y <;> cases z <;> simp [Solids.vec, Solids.pos, Solids.centroid] <;> try ring
  have l0 : Solids.len (Solids.vec ![3, t, t] ![x, y, z] 0) = Solids.len (Solids.vec ![3, t, t] ![x, z, y] 0) := by
    unfold Solids.len; congr 1
  have l1 : Solids.len (Solids.vec ![3, t, t] ![x, y, z] 1) = Solids.len (Solids.vec ![3, t, t] ![x, z, y] 2) := by
    unfold Solids.len; congr 1; cases y <;> simp [Solids.dot, Solids.vec, Solids.pos, Solids.centroid] <;> try ring
  have l2 : Solids.len (Solids.vec ![3, t, t] ![x, y, z] 2) = Solids.len (Solids.vec ![3, t, t] ![x, z, y] 1) := by
    unfold Solids.len; congr 1; cases z <;> simp [Solids.dot, Solids.vec, Solids.pos, Solids.centroid] <;> try ring
  have D1 : Solids.D ![3, t, t] ![x, y, z] = Solids.D ![3, t, t] ![x, z, y] := by
    unfold Solids.D
    rw [l0, l1, l2]
    have d1 : Solids.dot (Solids.vec ![3, t, t] ![x, y, z] 0) (Solids.vec ![3, t, t] ![x, y, z] 1) =
        Solids.dot (Solids.vec ![3, t, t] ![x, z, y] 2) (Solids.vec ![3, t, t] ![x, z, y] 0) := by
      cases x <;> cases y <;> simp [Solids.dot, Solids.vec, Solids.pos, Solids.centroid] <;> try ring
    have d2 : Solids.dot (Solids.vec ![3, t, t] ![x, y, z] 1) (Solids.vec ![3, t, t] ![x, y, z] 2) =
        Solids.dot (Solids.vec ![3, t, t] ![x, z, y] 1) (Solids.vec ![3, t, t] ![x, z, y] 2) := by
      cases y <;> cases z <;> simp [Solids.dot, Solids.vec, Solids.pos, Solids.centroid] <;> try ring
    have d3 : Solids.dot (Solids.vec ![3, t, t] ![x, y, z] 2) (Solids.vec ![3, t, t] ![x, y, z] 0) =
        Solids.dot (Solids.vec ![3, t, t] ![x, z, y] 0) (Solids.vec ![3, t, t] ![x, z, y] 1) := by
      cases x <;> cases z <;> simp [Solids.dot, Solids.vec, Solids.pos, Solids.centroid] <;> try ring
    rw [d1, d2, d3]; ring
  rw [Solids.weight, Solids.weight, N1, D1]

open Solids (octa opp H) in
/-- **Proposition 7.4.** On the solids P(3,t,t), 1 ≤ t ≤ 3, with their true solid-angle weights at
the centroid, there is exactly one switch from the star at 3e₁ to the family H. -/
theorem switch : ∃! s : ℝ, 199115767/100000000 < s ∧ s < 199115768/100000000 ∧
    ∀ (t : ℝ) (_ : 1 ≤ t) (_ : t ≤ 3) (ha : ∀ i, 0 < (![3, t, t] : Fin 3 → ℝ) i) (A : Finset (Fin 3 → Bool)),
      (t < s → (Optimal octa (Octa.P ha).weight A ↔ A = Realize.star octa (0, true))) ∧
      (s < t → (Optimal octa (Octa.P ha).weight A ↔ A = H)) ∧
      (t = s → (Optimal octa (Octa.P ha).weight A ↔ A = Realize.star octa (0, true) ∨ A = H)) := by
  obtain ⟨s, s1, s2, below, zero, above⟩ := one_zero
  have ne : Solids.star octa (0, true) ≠ H := by decide
  have main : ∀ (t : ℝ) (_ : 1 ≤ t) (_ : t ≤ 3) (ha : ∀ i, 0 < (![3, t, t] : Fin 3 → ℝ) i) (A : Finset (Fin 3 → Bool)),
      (t < s → (Optimal octa (Octa.P ha).weight A ↔ A = Realize.star octa (0, true))) ∧
      (s < t → (Optimal octa (Octa.P ha).weight A ↔ A = H)) ∧
      (t = s → (Optimal octa (Octa.P ha).weight A ↔ A = Realize.star octa (0, true) ∨ A = H)) := by
    intro t t1 t3 ha A
    have t0 : 0 < t := by linarith
    have pw : ∀ f, 0 < Solids.weight ![3, t, t] f := fun f => by rw [← Octa.weight_eq ha]; exact (Octa.P ha).weight_pos f
    rw [funext (Octa.weight_eq ha)]
    obtain ⟨d1, d2, d3, d4, d5, d6⟩ := data t t0
    have pos1 : 0 < quad ppp.n t := by simp [quad, ppp]; positivity
    have pos2 : 0 < quad mmm.n t := by simp [quad, mmm]; positivity
    have pos3 : 0 < quad ppm.n t := by simp [quad, ppm]; positivity
    have pos4 : 0 < quad mmp.n t := by simp [quad, mmp]; positivity
    have pos5 : 0 < quad pmm.n t := by simp [quad, pmm]; positivity
    have pos6 : 0 < quad mpp.n t := by simp [quad, mpp]; positivity
    have three : ∀ (A B : FaceData) (l : List Box), posAll A B 1 3 l = true → l.any (fun x => decide (x.L ≤ 3 ∧ 3 ≤ x.U)) = true →
        0 < hh A B t := by
      intro A B l h h'
      rcases t3.eq_or_lt with rfl | c
      · obtain ⟨x, hx, h''⟩ := List.any_eq_true.1 h'
        simp only [decide_eq_true_eq] at h''
        simp only [posAll, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
        obtain ⟨o, p⟩ := h.2 x hx
        have := ((Box.sound o A B).1 3 ⟨by exact_mod_cast h''.1, by exact_mod_cast h''.2⟩).1
        have p' : (0:ℝ) < (x.h A B).l := by exact_mod_cast p
        linarith
      · exact posAll_sound h (by push_cast; exact t1) (by push_cast; exact c)
    have w1 := (cmp d1 d2 pos1 pos2).2 (three _ _ _ check1 (by decide +kernel))
    have w2 := (cmp d3 d4 pos3 pos4).2 (three _ _ _ check2 (by decide +kernel))
    have w3 : Solids.weight ![3, t, t] ![false, true, false] < Solids.weight ![3, t, t] ![true, false, true] := by
      rw [swap_weight t false, swap_weight t true]; exact w2
    have w4 := cmp d5 d6 pos5 pos6
    have w5 : Solids.weight ![3, t, t] ![true, false, false] < Solids.weight ![3, t, t] ![false, true, true] ↔ hh pmm mpp t < 0 := by
      rw [cmp d6 d5 pos6 pos5]; unfold hh; constructor <;> intro h <;> linarith
    have o : ∀ x y z, opp ![x, y, z] = ![!x, !y, !z] := by decide
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · refine Solids.octa_unique pw _ (by decide) ?_ A
      refine Solids.all_faces fun x y z m => ?_
      have hx : x = true := by simpa [Realize.star, octa] using m
      subst hx
      rw [o]
      cases y <;> cases z
      · exact w4.2 (below t t1 h)
      · exact w3
      · exact w2
      · exact w1
    · refine Solids.octa_unique pw H (by decide) ?_ A
      intro f hf
      simp only [H, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> rw [o]
      · exact w1
      · exact w2
      · exact w3
      · exact w5.2 (above t h t3)
    · subst h
      have eq : Solids.weight ![3, t, t] ![true, false, false] = Solids.weight ![3, t, t] ![false, true, true] := by
        refine le_antisymm (not_lt.1 fun k => ?_) (not_lt.1 fun k => ?_)
        · have := w4.1 k; rw [zero] at this; exact lt_irrefl _ this
        · have := w5.1 k; rw [zero] at this; exact lt_irrefl _ this
      change Solids.Optimal octa _ A ↔ _
      rw [Solids.octa_optimal pw]
      have m1 : ∀ B : Finset (Fin 3 → Bool), (∀ f, (f ∈ B ↔ opp f ∉ B) ∧ (f ∈ B → Solids.weight ![3, t, t] (opp f) ≤ Solids.weight ![3, t, t] f)) →
          ![true, true, true] ∈ B ∧ ![true, true, false] ∈ B ∧ ![true, false, true] ∈ B := by
        intro B hB
        have k : ∀ f, Solids.weight ![3, t, t] (opp f) < Solids.weight ![3, t, t] f → f ∈ B := by
          intro f hf
          by_contra c
          have : opp f ∈ B := by by_contra d; exact c ((hB f).1.2 d)
          have := (hB _).2 this
          rw [Solids.octa_opp.invol] at this; linarith
        exact ⟨k _ (by rw [o]; exact w1), k _ (by rw [o]; exact w2), k _ (by rw [o]; exact w3)⟩
      constructor
      · intro hB
        obtain ⟨a1, a2, a3⟩ := m1 A hB
        have n1 := (hB _).1.1 a1; have n2 := (hB _).1.1 a2; have n3 := (hB _).1.1 a3
        rw [o] at n1 n2 n3
        simp only [Bool.not_true, Bool.not_false] at n1 n2 n3
        have n4 := (hB ![true, false, false]).1
        rw [o] at n4
        simp only [Bool.not_true, Bool.not_false] at n4
        by_cases c : (![true, false, false] : Fin 3 → Bool) ∈ A
        · left
          have c' := n4.1 c
          ext f; revert f
          refine Solids.all_faces fun x y z => ?_
          cases x <;> cases y <;> cases z <;> simp [a1, a2, a3, n1, n2, n3, c, c', Realize.star, octa]
        · right
          have c' : (![false, true, true] : Fin 3 → Bool) ∈ A := by by_contra d; exact c (n4.2 d)
          ext f; revert f
          refine Solids.all_faces fun x y z => ?_
          cases x <;> cases y <;> cases z <;> simp only [a1, a2, a3, n1, n2, n3, c, c', true_iff, false_iff] <;> decide
      · rintro (rfl | rfl)
        · intro f
          refine ⟨by revert f; decide, ?_⟩
          revert f
          refine Solids.all_faces fun x y z m => ?_
          have hx : x = true := by simpa [Realize.star, octa] using m
          subst hx
          rw [o]
          cases y <;> cases z
          · exact eq.ge
          · exact w3.le
          · exact w2.le
          · exact w1.le
        · intro f
          refine ⟨by revert f; decide, fun hf => ?_⟩
          simp only [H, Finset.mem_insert, Finset.mem_singleton] at hf
          rcases hf with rfl | rfl | rfl | rfl <;> rw [o]
          · exact w1.le
          · exact w2.le
          · exact w3.le
          · exact eq.le
  refine ⟨s, ⟨s1, s2, main⟩, ?_⟩
  rintro r ⟨r1, r2, hr⟩
  by_contra c
  -- between two different switches both families would be the only optimum
  have pos : ∀ x : ℝ, 1 < x → ∀ i, 0 < (![3, x, x] : Fin 3 → ℝ) i := fun x hx i => by
    fin_cases i <;> simp <;> linarith
  have ne' : Realize.star octa (0, true) ≠ H := by decide
  rcases lt_or_gt_of_ne c with k | k
  · have a := (hr ((r + s) / 2) (by linarith) (by linarith) (pos _ (by linarith)) H).2.1 (by linarith)
    have b := (main ((r + s) / 2) (by linarith) (by linarith) (pos _ (by linarith)) H).1 (by linarith)
    exact ne' (b.1 (a.2 rfl)).symm
  · have a := (hr ((r + s) / 2) (by linarith) (by linarith) (pos _ (by linarith)) H).1 (by linarith)
    have b := (main ((r + s) / 2) (by linarith) (by linarith) (pos _ (by linarith)) H).2.1 (by linarith)
    exact ne' (a.1 (b.2 rfl)).symm
end Realize.Switch
