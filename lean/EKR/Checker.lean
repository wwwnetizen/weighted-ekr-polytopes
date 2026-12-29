/-
  Exact arithmetic, and a checker for listed polytopes with its proof.
-/
import EKR.FrameWeights
import EKR.UniformTable
set_option linter.all false
set_option linter.deprecated false

open Set
open scoped RealInnerProductSpace Real
namespace Realize.Check

/-! ### Exact arithmetic: a list [c₀, c₁, ...] stands for c₀ + c₁ α + c₂ α² + ... -/

/-- α^d = red₀ + red₁ α + ..., and 10^18 α^i lies between lo_i and hi_i -/
structure Num where
  red : List ℤ
  lo : List ℤ
  hi : List ℤ

noncomputable def ev (α : ℝ) : List ℤ → ℝ
  | [] => 0
  | c :: l => c + α * ev α l

def Bd (α : ℝ) : ℕ → List ℤ → List ℤ → Prop
  | i, a :: l, b :: h => (a:ℝ) ≤ 10 ^ 18 * α ^ i ∧ 10 ^ 18 * α ^ i ≤ b ∧ Bd α (i + 1) l h
  | _, _, _ => True

structure Num.Ok (N : Num) (α : ℝ) : Prop where
  red : ev α N.red = α ^ N.red.length
  bd : Bd α 0 N.lo N.hi

def add : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a, [] => a
  | x :: a, y :: b => (x + y) :: add a b
def smul (c : ℤ) (l : List ℤ) : List ℤ := l.map (c * ·)
def mulX (red r : List ℤ) : List ℤ :=
  if r.length = red.length then add (0 :: r.dropLast) (smul (r.getLastD 0) red) else 0 :: r
def mul (red : List ℤ) : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | c :: a, b => add (smul c b) (mulX red (mul red a b))
def low : List ℤ → List ℤ → List ℤ → Option ℤ
  | [], _, _ => some 0
  | c :: r, a :: l, b :: h => (low r l h).map (· + if 0 ≤ c then c * a else c * b)
  | _, _, _ => none
def isPos (N : Num) (r : List ℤ) : Bool := match low r N.lo N.hi with
  | some x => decide (0 < x)
  | none => false
def isZero (r : List ℤ) : Bool := r.all (· == 0)
def sub (a b : List ℤ) : List ℤ := add a (smul (-1) b)

variable {α : ℝ}
theorem ev_add : ∀ a b, ev α (add a b) = ev α a + ev α b
  | [], b => by simp [add, ev]
  | x :: a, [] => by simp [add, ev]
  | x :: a, y :: b => by simp only [add, ev, ev_add a b]; push_cast; ring
theorem ev_smul (c : ℤ) : ∀ a, ev α (smul c a) = c * ev α a
  | [] => by simp [smul, ev]
  | x :: a => by
    have := ev_smul c a
    simp only [smul, List.map_cons, ev] at this ⊢; rw [this]; push_cast; ring
theorem ev_sub (a b) : ev α (sub a b) = ev α a - ev α b := by rw [sub, ev_add, ev_smul]; push_cast; ring
theorem ev_append : ∀ (a : List ℤ) (c : ℤ), ev α (a ++ [c]) = ev α a + c * α ^ a.length
  | [], c => by simp [ev]
  | x :: a, c => by simp only [List.cons_append, ev, ev_append a c, List.length_cons]; ring
theorem ev_mulX {N : Num} (h : N.Ok α) (r : List ℤ) : ev α (mulX N.red r) = α * ev α r := by
  unfold mulX
  split_ifs with e
  · rcases List.eq_nil_or_concat r with rfl | ⟨l, c, rfl⟩
    · have h0 : N.red = [] := List.length_eq_zero_iff.1 e.symm
      rw [h0]; simp [add, smul, ev]
    · rw [ev_add, ev_smul, h.red, ← e]
      simp only [List.concat_eq_append, List.dropLast_concat, List.length_append, List.length_singleton, ev, ev_append]
      rw [show (l ++ [c]).getLastD 0 = c by simp]
      push_cast; ring
  · simp [ev]
theorem ev_mul {N : Num} (h : N.Ok α) : ∀ a b, ev α (mul N.red a b) = ev α a * ev α b
  | [], b => by simp [mul, ev]
  | c :: a, b => by simp only [mul, ev_add, ev_smul, ev_mulX h, ev_mul h a b, ev]; ring
theorem ev_zero : ∀ {r}, isZero r = true → ev α r = 0
  | [], _ => rfl
  | c :: r, h => by
    simp only [isZero, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rw [ev, h.1, ev_zero (r := r) h.2]; simp
theorem low_le : ∀ (r l h : List ℤ) (i : ℕ) (x : ℤ), Bd α i l h → low r l h = some x → (x:ℝ) ≤ 10 ^ 18 * (α ^ i * ev α r)
  | [], _, _, i, x, _, e => by simp only [low, Option.some.injEq] at e; subst e; simp [ev]
  | c :: r, a :: l, b :: h, i, x, bd, e => by
    simp only [low, Option.map_eq_some_iff] at e
    obtain ⟨y, hy, rfl⟩ := e
    obtain ⟨b1, b2, b3⟩ := bd
    have ih := low_le r l h (i + 1) y b3 hy
    have k : ((if 0 ≤ c then c * a else c * b : ℤ) : ℝ) ≤ 10 ^ 18 * α ^ i * c := by
      split_ifs with s
      · have : (0:ℝ) ≤ c := by exact_mod_cast s
        push_cast; nlinarith
      · have : (c:ℝ) ≤ 0 := by exact_mod_cast (not_le.1 s).le
        push_cast; nlinarith
    rw [Int.cast_add, ev]
    have : 10 ^ 18 * (α ^ i * (c + α * ev α r)) = 10 ^ 18 * α ^ i * c + 10 ^ 18 * (α ^ (i + 1) * ev α r) := by ring
    rw [this]; linarith
  | _ :: _, [], _, _, _, _, e => by simp [low] at e
  | _ :: _, _ :: _, [], _, _, _, e => by simp [low] at e
theorem ev_pos {N : Num} (h : N.Ok α) {r} (e : isPos N r = true) : 0 < ev α r := by
  unfold isPos at e
  split at e
  · rename_i x hx
    have := low_le r _ _ 0 x h.bd hx
    have x0 : (0:ℝ) < x := by exact_mod_cast (of_decide_eq_true e)
    rw [pow_zero, one_mul] at this
    by_contra c; push Not at c
    have : (10:ℝ) ^ 18 * ev α r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) c
    linarith
  · simp at e

/-- a point with exact coordinates -/
structure Pt where
  x : List ℤ
  y : List ℤ
  z : List ℤ
  deriving DecidableEq, Inhabited
noncomputable def Pt.ev (α : ℝ) (p : Pt) : E := !₂[Check.ev α p.x, Check.ev α p.y, Check.ev α p.z]
def Pt.add (p q : Pt) : Pt := ⟨Check.add p.x q.x, Check.add p.y q.y, Check.add p.z q.z⟩
def Pt.dot (N : Num) (p q : Pt) : List ℤ :=
  Check.add (Check.add (mul N.red p.x q.x) (mul N.red p.y q.y)) (mul N.red p.z q.z)
def neg (l : List ℤ) : List ℤ := l.map (-·)
theorem ev_neg : ∀ l, ev α (neg l) = - ev α l
  | [] => by simp [neg, ev]
  | c :: l => by have := ev_neg l; simp only [neg, List.map_cons, ev] at this ⊢; rw [this]; push_cast; ring
theorem Pt.ev_add (p q : Pt) : (p.add q).ev α = p.ev α + q.ev α := by
  ext i; fin_cases i <;> simp [Pt.ev, Pt.add, Check.ev_add]
theorem Pt.ev_dot {N : Num} (h : N.Ok α) (p q : Pt) : Check.ev α (p.dot N q) = ⟪p.ev α, q.ev α⟫ := by
  rw [inn, Pt.dot, Check.ev_add, Check.ev_add, ev_mul h, ev_mul h, ev_mul h]; rfl
def sum (l : List Pt) : Pt := l.foldr Pt.add ⟨[], [], []⟩
theorem ev_sum : ∀ l : List Pt, (sum l).ev α = (l.map (Pt.ev α)).sum
  | [] => by ext i; fin_cases i <;> simp [sum, Pt.ev, ev]
  | p :: l => by
    have := ev_sum l
    simp only [sum, List.foldr_cons, List.map_cons, List.sum_cons] at this ⊢
    rw [Pt.ev_add, this]

/-! ### The checklist for a polytope with given corners and normals -/

/-- exact data: corners; for each face its corners in order, a normal m and an offset b > 0 -/
structure Geo where
  num : Num
  pts : List Pt
  cyc : List (List ℕ)
  nrm : List Pt
  off : List (List ℤ)

/-- corner v lies on face f, as stored in `Uniform.Solid` -/
def inc (S : Uniform.Solid) (f : Fin S.faces.length) (v : Fin S.corners) : Prop := (S.faces[f]).2.testBit v = true
instance (S) : ∀ f v, Decidable (inc S f v) := fun _ _ => inferInstanceAs (Decidable (_ = true))

def at' (l : List ℕ) (i : ℕ) : ℕ := l.getD i 0

def faceOk (S : Uniform.Solid) (G : Geo) (f : ℕ) (F : Uniform.Face) (L : List ℕ) (m : Pt) (b : List ℤ) : Bool :=
  L.length == F.1 && decide (3 ≤ F.1) && L.all (fun v => decide (v < S.corners)) &&
  (List.range S.corners).all (fun v => F.2.testBit v == L.contains v) &&
  isPos G.num b &&
  G.pts.zipIdx.all (fun p => let t := sub b (m.dot G.num p.1); if F.2.testBit p.2 then isZero t else isPos G.num t) &&
  (List.range F.1).all (fun i => S.faces.any fun g => g.2.testBit (at' L i) && g.2.testBit (at' L ((i + 1) % F.1)) &&
    (List.range F.1).all fun j => !g.2.testBit (at' L j) || j == i || j == (i + 1) % F.1) &&
  S.faces.zipIdx.all (fun g => g.2 == f || L.any fun v => !g.1.2.testBit v)

def frameOk (S : Uniform.Solid) (G : Geo) : Bool :=
  G.pts.length == S.corners && G.cyc.length == S.faces.length && G.nrm.length == S.faces.length && G.off.length == S.faces.length &&
  decide (0 < S.faces.length) &&
  (List.range S.faces.length).all (fun f => faceOk S G f (S.faces.getD f (0, 0)) (G.cyc.getD f []) (G.nrm.getD f default) (G.off.getD f [])) &&
  (List.range S.corners).all fun v => let st := S.faces.filter fun g => g.2.testBit v
    (List.range S.corners).all fun w => w == v || st.any fun g => !g.2.testBit w

/-- what the checklist gives -/
structure Good (S : Uniform.Solid) (G : Geo) (α : ℝ) (D : Frame (inc S)) : Prop where
  p : ∀ v, D.p v = (G.pts.getD v default).ev α
  k : ∀ f : Fin S.faces.length, D.k f + 3 = (S.faces[f]).1
  c : ∀ (f : Fin S.faces.length) i, (D.c f i : ℕ) = at' (G.cyc.getD f []) i.val
  ν : ∀ f : Fin S.faces.length, D.ν f = (ev α (G.off.getD f []))⁻¹ • (G.nrm.getD f default).ev α
  b : ∀ f : Fin S.faces.length, 0 < ev α (G.off.getD f [])

theorem succ_val {n : ℕ} (i : ZMod (n + 3)) : (i + 1).val = (i.val + 1) % (n + 3) := by
  rw [ZMod.val_add, ZMod.val_one'' (by omega)]

theorem frame_of {S : Uniform.Solid} {G : Geo} {α : ℝ} (hN : G.num.Ok α) (h : frameOk S G = true) :
    ∃ D : Frame (inc S), Good S G α D := by
  simp only [frameOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨l1, l2⟩, l3⟩, l4⟩, l5⟩, hf⟩, hv⟩ := h
  have hf : ∀ f : Fin S.faces.length, faceOk S G f (S.faces[f]) (G.cyc.getD f []) (G.nrm.getD f default) (G.off.getD f []) = true := by
    intro f
    have := hf f f.2
    rwa [List.getD_eq_getElem _ _ f.2] at this
  simp only [faceOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range, List.any_eq_true,
    Bool.or_eq_true, Bool.not_eq_true'] at hf
  choose hh h8 using hf
  choose hh h7 using hh
  choose hh h6 using hh
  choose hh h5 using hh
  choose hh h4 using hh
  choose hh h3 using hh
  choose h1 h2 using hh
  -- corners in range
  have cr : ∀ (f : Fin S.faces.length) (i : ℕ), i < (S.faces[f]).1 → at' (G.cyc.getD f []) i < S.corners ∧ at' (G.cyc.getD f []) i ∈ G.cyc.getD f [] := by
    intro f i hi
    have hi' : i < (G.cyc.getD f []).length := by rw [h1]; exact hi
    have : at' (G.cyc.getD f []) i ∈ G.cyc.getD f [] := by
      rw [at', List.getD_eq_getElem _ _ hi']; exact List.getElem_mem _
    exact ⟨h3 f _ this, this⟩
  have k3 : ∀ f : Fin S.faces.length, (S.faces[f]).1 - 3 + 3 = (S.faces[f]).1 := fun f => by have := h2 f; omega
  have vl : ∀ (f : Fin S.faces.length) (i : ZMod ((S.faces[f]).1 - 3 + 3)), i.val < (S.faces[f]).1 := fun f i => by
    exact lt_of_lt_of_eq (ZMod.val_lt i) (k3 f)
  set c : ∀ f : Fin S.faces.length, ZMod ((S.faces[f]).1 - 3 + 3) → Fin S.corners := fun f i =>
    ⟨at' (G.cyc.getD f []) i.val, (cr f _ (vl f i)).1⟩ with hc
  have cs : ∀ (f : Fin S.faces.length) (i : ZMod ((S.faces[f]).1 - 3 + 3)), (c f (i + 1) : ℕ) = at' (G.cyc.getD f []) ((i.val + 1) % (S.faces[f]).1) := by
    intro f i
    exact congrArg (at' _) ((succ_val i).trans (congrArg (fun m => (i.val + 1) % m) (k3 f)))
  have memL : ∀ (f : Fin S.faces.length) (v : Fin S.corners), inc S f v ↔ (v : ℕ) ∈ G.cyc.getD f [] := by
    intro f v
    have := h4 f v v.2
    rw [inc, this, List.contains_iff_mem]
  have surj : ∀ (f : Fin S.faces.length) (i : ℕ), i < (S.faces[f]).1 → ∃ j : ZMod ((S.faces[f]).1 - 3 + 3), j.val = i := by
    intro f i hi
    exact ⟨(i : ZMod _), ZMod.val_natCast_of_lt (by rw [k3]; exact hi)⟩
  have bp : ∀ f : Fin S.faces.length, 0 < ev α (G.off.getD f []) := fun f => ev_pos hN (h5 f)
  have pv : ∀ v : Fin S.corners, (G.pts.getD v default, (v:ℕ)) ∈ G.pts.zipIdx := by
    intro v
    have : (v:ℕ) < G.pts.length := by rw [l1]; exact v.2
    rw [List.getD_eq_getElem _ _ this, List.mk_mem_zipIdx_iff_getElem?]
    exact List.getElem?_eq_getElem this
  have val : ∀ (f : Fin S.faces.length) (v : Fin S.corners),
      (inc S f v → ⟪(G.nrm.getD f default).ev α, (G.pts.getD v default).ev α⟫ = ev α (G.off.getD f [])) ∧
      (¬ inc S f v → ⟪(G.nrm.getD f default).ev α, (G.pts.getD v default).ev α⟫ < ev α (G.off.getD f [])) := by
    intro f v
    have := h6 f _ (pv v)
    simp only at this
    constructor
    · intro hi
      have hi : (S.faces[f]).2.testBit v = true := hi
      rw [if_pos hi] at this
      have := ev_zero (α := α) this
      rw [ev_sub, Pt.ev_dot hN] at this; linarith
    · intro hi
      have hi : ¬ (S.faces[f]).2.testBit v = true := hi
      rw [if_neg hi] at this
      have := ev_pos hN this
      rw [ev_sub, Pt.ev_dot hN] at this; linarith
  have nn : ∀ (f : Fin S.faces.length) (v : Fin S.corners), ⟪(ev α (G.off.getD f []))⁻¹ • (G.nrm.getD f default).ev α, (G.pts.getD v default).ev α⟫ =
      (ev α (G.off.getD f []))⁻¹ * ⟪(G.nrm.getD f default).ev α, (G.pts.getD v default).ev α⟫ := fun f v => by rw [inner_smul_left]; rfl
  have ex : ∀ (f : Fin S.faces.length) (i : ZMod ((S.faces[f]).1 - 3 + 3)), ∃ g : Fin S.faces.length,
      (inc S g (c f i) ∧ inc S g (c f (i + 1))) ∧ ∀ j, inc S g (c f j) → j = i ∨ j = i + 1 := by
    intro f i
    obtain ⟨g, hg, ⟨g1, g2⟩, g3⟩ := h7 f i.val (vl f i)
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hg
    refine ⟨⟨n, hn⟩, ⟨g1, by rw [inc, cs]; exact g2⟩, fun j hj => ?_⟩
    rcases g3 j.val (vl f j) with (a | a) | a
    · exact absurd (show (S.faces[n]).2.testBit (at' (G.cyc.getD f []) j.val) = true from hj) (by rw [a]; simp)
    · exact Or.inl (ZMod.val_injective _ a)
    · refine Or.inr (ZMod.val_injective _ ?_)
      exact a.trans ((succ_val i).trans (congrArg (fun m => (i.val + 1) % m) (k3 f))).symm
  choose nb nb1 nb2 using ex
  refine ⟨{ p := fun v => (G.pts.getD v default).ev α
            ν := fun f => (ev α (G.off.getD f []))⁻¹ • (G.nrm.getD f default).ev α
            k := fun f => (S.faces[f]).1 - 3
            c := c
            mem := ?_, le := ?_, eq := ?_, nb := nb, nb₁ := nb1, nb₂ := nb2, face := ?_, vert := ?_ },
    ⟨fun _ => rfl, k3, fun _ _ => rfl, fun _ => rfl, bp⟩⟩
  · intro f v
    rw [memL]
    constructor
    · intro hm
      obtain ⟨n, hn, e⟩ := List.getElem_of_mem hm
      obtain ⟨j, hj⟩ := surj f n (by rw [← h1]; exact hn)
      refine ⟨j, Fin.ext ?_⟩
      change at' _ j.val = _
      rw [hj, at', List.getD_eq_getElem _ _ hn, e]
    · rintro ⟨i, rfl⟩; exact (cr f _ (vl f i)).2
  · intro f v
    rw [nn, inv_mul_le_iff₀ (bp f), mul_one]
    by_cases hi : inc S f v
    · exact ((val f v).1 hi).le
    · exact ((val f v).2 hi).le
  · intro f v
    rw [nn, inv_mul_eq_iff_eq_mul₀ (bp f).ne', mul_one]
    refine ⟨(val f v).1, fun e => ?_⟩
    by_contra hi; exact ((val f v).2 hi).ne e
  · intro f g gf
    have := h8 f (S.faces[g], (g:ℕ)) (by rw [List.mk_mem_zipIdx_iff_getElem?]; exact List.getElem?_eq_getElem g.2)
    rcases this with a | ⟨v, v1, v2⟩
    · exact absurd (Fin.ext a) gf
    · have vlt := h3 f v v1
      exact ⟨⟨v, vlt⟩, (memL f ⟨v, vlt⟩).2 v1, by rw [inc]; simpa using v2⟩
  · intro v w wv
    have := hv v v.2 w w.2
    simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, List.mem_filter, Bool.not_eq_true'] at this
    rcases this with a | ⟨g, ⟨g1, g2⟩, g3⟩
    · exact absurd (Fin.ext a) wv
    · obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem g1
      exact ⟨⟨n, hn⟩, g2, by rw [inc]; simpa using g3⟩

/-! ### The checklist for a uniform solid -/

/-- 2 cos(2π/n) in terms of α, for the numbers n that occur -/
structure Num.Cos (α : ℝ) (τ : ℕ → List ℤ) : Prop where
  eq : ∀ n ∈ [3, 4, 5, 6, 8, 10], isZero (τ n) = false ∨ n = 4 → ev α (τ n) = 2 * Real.cos (2 * π / n)

/-- corners only; the normal of a face is the sum of its corners -/
structure Exact where
  num : Num
  tau : ℕ → List ℤ
  pts : List Pt
  cyc : List (List ℕ)

def Exact.geo (X : Exact) : Geo :=
  let m := X.cyc.map fun L => sum (L.map fun v => X.pts.getD v default)
  ⟨X.num, X.pts, X.cyc, m, List.zipWith (fun L m => m.dot X.num (X.pts.getD (at' L 0) default)) X.cyc m⟩

def uniOk (S : Uniform.Solid) (X : Exact) : Bool :=
  let G := X.geo
  let N := (X.pts.getD 0 default).dot X.num (X.pts.getD 0 default)
  let M := (X.pts.getD (at' (X.cyc.getD 0 []) 0) default).dot X.num (X.pts.getD (at' (X.cyc.getD 0 []) 1) default)
  frameOk S G &&
  X.pts.all (fun p => isZero (sub (p.dot X.num p) N) && X.pts.contains ⟨p.y, p.z, p.x⟩ && X.pts.contains ⟨neg p.x, neg p.y, p.z⟩) &&
  (List.range S.faces.length).all fun f =>
    let n := (S.faces.getD f (0, 0)).1
    let L := X.cyc.getD f []
    let b := G.off.getD f []
    [3, 4, 5, 6, 8, 10].contains n && (!isZero (X.tau n) || n == 4) &&
    (List.range n).all (fun i => isZero (sub ((X.pts.getD (at' L i) default).dot X.num (X.pts.getD (at' L ((i + 1) % n)) default)) M)) &&
    isZero (sub (smul (2 * n) M) (add (mul X.num.red (X.tau n) (sub (smul n N) b)) (smul 2 b)))

/-- **What Lean concludes from the checklist.** The solid with the listed corners exists, its faces are
the listed ones, all corners have the same distance from 0 and all sides the same length (so the faces are
regular polygons), its centroid is 0, and the weight of a face is given by Lemma 6.1. -/
theorem uniform_of {S : Uniform.Solid} {X : Exact} {α : ℝ} (hN : X.num.Ok α) (hτ : Num.Cos α X.tau) (h : uniOk S X = true) :
    ∃ (R : Realization (inc S)) (k r s : ℝ), (∀ v, R.p v = (X.pts.getD v default).ev α) ∧ 0 < r ∧ 0 < s ∧
      (∀ v, ‖R.p v‖ = r) ∧
      (∀ f : Fin S.faces.length, 3 ≤ (S.faces[f]).1 ∧ ∃ m : ℕ, m + 3 = (S.faces[f]).1 ∧ ∃ c : ZMod (m + 3) → Fin S.corners,
        Function.Injective c ∧ (∀ v, inc S f v ↔ ∃ i, c i = v) ∧ ∀ i, ‖R.p (c (i + 1)) - R.p (c i)‖ = s) ∧
      R.centroid = 0 ∧ 0 < k ∧ k < 1 ∧
      (let N := ev α ((X.pts.getD 0 default).dot X.num (X.pts.getD 0 default))
       let M := ev α ((X.pts.getD (at' (X.cyc.getD 0 []) 0) default).dot X.num (X.pts.getD (at' (X.cyc.getD 0 []) 1) default))
       0 < N ∧ 0 < N + M ∧ k ^ 2 * (2 * N) = N + M) ∧
      ∀ f : Fin S.faces.length, R.weight f = Heavier.weight k (S.faces[f]).1 ∧ Real.cos (π / (S.faces[f]).1) < k := by
  simp only [uniOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  obtain ⟨D, g⟩ := frame_of (G := X.geo) hN h0
  have fr := h0
  simp only [frameOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at fr
  obtain ⟨⟨⟨⟨⟨⟨l1, l2⟩, l3⟩, l4⟩, l5⟩, -⟩, -⟩ := fr
  have l1 : X.pts.length = S.corners := l1
  have l2 : X.cyc.length = S.faces.length := l2
  have gp : ∀ v, D.p v = (X.pts.getD v default).ev α := g.p
  have pm : ∀ v : Fin S.corners, X.pts.getD v default ∈ X.pts := fun v => by
    rw [List.getD_eq_getElem _ _ (by rw [l1]; exact v.2)]; exact List.getElem_mem _
  set N := Check.ev α ((X.pts.getD 0 default).dot X.num (X.pts.getD 0 default)) with hNd
  set M := Check.ev α ((X.pts.getD (at' (X.cyc.getD 0 []) 0) default).dot X.num (X.pts.getD (at' (X.cyc.getD 0 []) 1) default)) with hMd
  have nN : ∀ v, ⟪D.p v, D.p v⟫ = N := fun v => by
    have := ev_zero (α := α) (h1 _ (pm v)).1.1
    rw [ev_sub, Pt.ev_dot hN, ← gp] at this; linarith
  have clo : ∀ q ∈ X.pts, ∃ w : Fin S.corners, X.pts.getD w default = q := fun q hq => by
    obtain ⟨n, hn, e⟩ := List.getElem_of_mem hq
    exact ⟨⟨n, by rw [← l1]; exact hn⟩, by rw [List.getD_eq_getElem _ _ hn]; exact e⟩
  have s1 : ∀ v, ∃ w, (!₂[D.p v 1, D.p v 2, D.p v 0] : E) = D.p w := fun v => by
    have := (h1 _ (pm v)).1.2
    obtain ⟨w, hw⟩ := clo _ (List.contains_iff_mem.1 this)
    refine ⟨w, ?_⟩
    rw [gp w, hw, gp v]; ext i; fin_cases i <;> rfl
  have s2 : ∀ v, ∃ w, (!₂[-D.p v 0, -D.p v 1, D.p v 2] : E) = D.p w := fun v => by
    have := (h1 _ (pm v)).2
    obtain ⟨w, hw⟩ := clo _ (List.contains_iff_mem.1 this)
    refine ⟨w, ?_⟩
    rw [gp w, hw, gp v]; ext i; fin_cases i <;> simp [Pt.ev, ev_neg]
  haveI ne : Nonempty (Fin S.faces.length) := ⟨⟨0, l5⟩⟩
  -- 0 is the mean of four corners
  have z0 : (0:E) ∈ convexHull ℝ (range D.p) := by
    set v := D.c ⟨0, l5⟩ 0
    obtain ⟨a, ha⟩ := s2 v
    obtain ⟨b1, hb1⟩ := s1 v
    obtain ⟨b2, hb2⟩ := s1 b1
    obtain ⟨b3, hb3⟩ := s2 b2
    obtain ⟨b, hb⟩ := s1 b3
    obtain ⟨c2, hc2⟩ := s2 b1
    obtain ⟨c3, hc3⟩ := s1 c2
    obtain ⟨c, hc⟩ := s1 c3
    have mem : ∀ v, D.p v ∈ convexHull ℝ (range D.p) := D.p_hull
    have K := convex_convexHull ℝ (range D.p)
    have m1 := K (mem v) (mem a) (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
    have m2 := K (mem b) (mem c) (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
    have m3 := K m1 m2 (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
    convert m3 using 1
    rw [← hb, ← hb3, ← hb2, ← hb1, ← hc, ← hc3, ← hc2, ← hb1, ← ha]
    ext i; fin_cases i <;> simp <;> ring
  -- the faces
  have F : ∀ f : Fin S.faces.length, (∀ i, ⟪D.q f i, D.q f (i + 1)⟫ = M) ∧
      M = Real.cos (2 * π / ((D.k f + 3 : ℕ) : ℝ)) * (N - ev α (X.geo.off.getD f []) / ((D.k f + 3 : ℕ) : ℝ)) + ev α (X.geo.off.getD f []) / ((D.k f + 3 : ℕ) : ℝ) := by
    intro f
    obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := h2 f f.2
    rw [List.getD_eq_getElem _ _ f.2] at a1 a2 a3 a4
    have kf := g.k f
    constructor
    · intro i
      have vl : i.val < (S.faces[f]).1 := by exact lt_of_lt_of_eq (ZMod.val_lt i) kf
      have := ev_zero (α := α) (a3 i.val vl)
      rw [ev_sub, Pt.ev_dot hN] at this
      have sv : (i + 1).val = (i.val + 1) % (S.faces[f]).1 := (succ_val i).trans (congrArg (fun m => (i.val + 1) % m) kf)
      rw [Frame.q, Frame.q, gp, gp, g.c, g.c, sv]
      change ⟪(X.pts.getD (at' (X.cyc.getD f []) _) default).ev α, (X.pts.getD (at' (X.cyc.getD f []) _) default).ev α⟫ = M
      exact sub_eq_zero.1 this
    · have := ev_zero (α := α) a4
      rw [ev_sub, ev_add, ev_smul, ev_smul, ev_mul hN, ev_sub, ev_smul,
        hτ.eq _ (List.contains_iff_mem.1 a1) (by rcases a2 with a | a; exact Or.inl a; exact Or.inr a)] at this
      rw [kf]
      have n0 : (0:ℝ) < ((S.faces[f]).1 : ℝ) := by rw [← kf]; positivity
      have e : ∀ x : ℝ, 2 * ((S.faces[f]).1 : ℝ) * (M - x) = 0 → M = x := fun x hx => by
        rcases mul_eq_zero.1 hx with a | a
        · linarith
        · linarith
      apply e
      push_cast at this
      field_simp
      linear_combination this
  -- the centre of a face
  have osum : ∀ f : Fin S.faces.length, D.o f = ((D.k f + 3 : ℕ) : ℝ)⁻¹ • (X.geo.nrm.getD f default).ev α := by
    intro f
    have lf : (f:ℕ) < X.cyc.length := by rw [l2]; exact f.2
    have e : X.geo.nrm.getD f default = sum ((X.cyc.getD f []).map fun v => X.pts.getD v default) := by
      change (X.cyc.map _).getD _ _ = _
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact lf), List.getElem_map, List.getD_eq_getElem _ _ lf]
    have len : (X.cyc.getD f []).length = D.k f + 3 := by
      rw [g.k f]
      have := h0
      simp only [frameOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at this
      have := this.1.2 f f.2
      simp only [faceOk, Bool.and_eq_true, beq_iff_eq] at this
      rw [List.getD_eq_getElem _ _ f.2] at this
      exact this.1.1.1.1.1.1.1
    rw [e, ev_sum, Frame.o, ← Finset.smul_sum]
    congr 1
    rw [List.map_map]
    have : ∀ (L : List ℕ) (φ : ℕ → E) (n : ℕ), L.length = n + 3 → (L.map φ).sum = ∑ i : ZMod (n + 3), φ (at' L i.val) := by
      intro L φ n hL
      have h1 : (L.map φ).sum = ∑ i : Fin L.length, φ (L[i]) := by
        rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem <;> simp
      rw [h1]
      refine Fintype.sum_equiv (finCongr hL) _ _ fun i => ?_
      change φ _ = φ (at' L i.val)
      rw [at', List.getD_eq_getElem _ _ i.2]; rfl
    rw [this _ _ _ len]
    exact Finset.sum_congr rfl fun i _ => by rw [Frame.q, gp, g.c]; rfl
  have oq : ∀ (f : Fin S.faces.length) i, ⟪D.o f, D.q f i⟫ = ev α (X.geo.off.getD f []) / ((D.k f + 3 : ℕ) : ℝ) := by
    intro f i
    have := D.ν_q f i
    rw [g.ν, inner_smul_left] at this
    simp only [conj_trivial] at this
    rw [inv_mul_eq_iff_eq_mul₀ (g.b f).ne', mul_one] at this
    have this : ⟪(X.geo.nrm.getD f default).ev α, D.q f i⟫ = ev α (X.geo.off.getD f []) := this
    rw [osum, inner_smul_left, this]; simp only [conj_trivial]; ring
  have reg := fun f => D.regular z0 f (N := N) (M := M) (fun i => nN _) (F f).1 (oq f) (F f).2
  have cen : (D.real z0).centroid = 0 := (D.real z0).centroid_zero s1 s2
  have f0 : Fin S.faces.length := ⟨0, l5⟩
  have NN : 0 < N := by
    have := D.det_ne f0 0
    rw [← nN (D.c f0 0), real_inner_self_eq_norm_sq]
    refine pow_pos (norm_pos_iff.2 fun z => this ?_) 2
    rw [show D.q f0 0 = 0 from z, det, cr_inn]; simp
  have MN : M < N := by
    have := (reg f0).2.2.1
    rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one (by linarith)] at this; linarith
  have NMp : 0 < N + M := by
    have := Real.sqrt_pos.1 (reg f0).2.1
    exact (div_pos_iff_of_pos_right (by linarith)).1 this
  refine ⟨D.real z0, √((N + M) / (2 * N)), √N, √(2 * (N - M)), gp, Real.sqrt_pos.2 NN, Real.sqrt_pos.2 (by linarith), fun v => ?_, fun f => ?_, cen,
    (reg f0).2.1, (reg f0).2.2.1, ⟨NN, NMp, by rw [Real.sq_sqrt (by positivity)]; field_simp⟩, fun f => ?_⟩
  · change ‖D.p v‖ = _
    rw [← nN v, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  · refine ⟨by have := g.k f; omega, D.k f, g.k f, D.c f, fun i j hij => ?_, D.mem f, fun i => ?_⟩
    · -- different positions carry different corners
      have a := D.nb₂ f i j (by rw [← hij]; exact (D.nb₁ f i).1)
      have b := D.nb₂ f (i - 1) j (by rw [← hij]; have := (D.nb₁ f (i - 1)).2; rwa [sub_add_cancel] at this)
      rcases a with a | a
      · exact a.symm
      · rcases b with b | b
        · exact absurd (Or.inl (a.symm.trans b)) (D.ne2 f i)
        · rw [b]; ring
    · change ‖D.p (D.c f (i + 1)) - D.p (D.c f i)‖ = _
      have := (F f).1 i
      rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by linarith) (norm_nonneg _), ← real_inner_self_eq_norm_mul_norm,
        inner_sub_left, inner_sub_right, inner_sub_right, nN, nN, real_inner_comm]
      rw [Frame.q, Frame.q] at this
      rw [real_inner_comm] at this ⊢; linarith
  · have := reg f
    rw [g.k f] at this
    exact ⟨by rw [Realization.weight, cen]; exact this.1, this.2.2.2⟩
end Realize.Check
