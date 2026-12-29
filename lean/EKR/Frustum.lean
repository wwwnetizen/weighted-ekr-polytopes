/-
  Example 5.7.
-/
import EKR.UniformData
import EKR.Switch
import EKR.Trig
set_option linter.all false
set_option linter.deprecated false

open Set MeasureTheory
open scoped RealInnerProductSpace Real
namespace Realize

/-- renaming faces and vertices -/
noncomputable def Realization.rename {F V F' V' : Type} {inc : F → V → Prop} {inc' : F' → V' → Prop} (R : Realization inc)
    (eF : F' ≃ F) (eV : V' ≃ V) (h : ∀ f v, inc' f v ↔ inc (eF f) (eV v)) : Realization inc' where
  p v := R.p (eV v)
  a f := R.a (eF f)
  b f := R.b (eF f)
  hull := by
    have : range (fun v => R.p (eV v)) = range R.p := eV.surjective.range_comp R.p
    rw [this, R.hull]; ext x
    exact ⟨fun k f => k _, fun k f => by have := k (eF.symm f); rwa [eF.apply_symm_apply] at this⟩
  inside := by obtain ⟨x, hx⟩ := R.inside; exact ⟨x, fun f => hx _⟩
  facet f := by
    obtain ⟨x, hx, k⟩ := R.facet (eF f)
    exact ⟨x, hx, fun g hg => k _ fun e => hg (eF.injective e)⟩
  vertex v := by
    obtain ⟨u, k, a, b⟩ := R.vertex (eV v)
    exact ⟨u, k, a, fun w hw => b _ fun e => hw (eV.injective e)⟩
  inc_iff f v := by rw [h, R.inc_iff]

theorem Realization.rename_weight {F V F' V' : Type} {inc : F → V → Prop} {inc' : F' → V' → Prop} (R : Realization inc)
    (eF : F' ≃ F) (eV : V' ≃ V) (h : ∀ f v, inc' f v ↔ inc (eF f) (eV v)) (f : F') :
    (R.rename eF eV h).weight f = R.weight (eF f) := by
  have b : (R.rename eF eV h).body = R.body := by
    change convexHull ℝ (range fun v => R.p (eV v)) = convexHull ℝ (range R.p)
    rw [show range (fun v => R.p (eV v)) = range R.p from eV.surjective.range_comp R.p]
  have c : (R.rename eF eV h).centroid = R.centroid := by rw [centroid, centroid, b]
  have fc : (R.rename eF eV h).face f = R.face (eF f) := by rw [face, face, b]; rfl
  rw [weight, weight, c, solid_eq, solid_eq, cone, cone, fc]

/-- a triangular face is seen between its three corners -/
theorem Frame.tri {F V : Type} [Fintype F] [Nonempty F] [Finite V] {inc : F → V → Prop} (D : Frame inc)
    (z0 : (0:E) ∈ convexHull ℝ (range D.p)) (f : F) (a b c : V) (h : ∀ v, inc f v ↔ v = a ∨ v = b ∨ v = c) (hk : D.k f = 0) :
    (D.real z0).solid 0 f = ang (cone3 (D.p a) (D.p b) (D.p c)) := by
  rw [Realization.solid_eq]
  have on : ∀ v, inc f v → ⟪D.ν f, D.p v⟫ = 1 := fun v => (D.eq f v).1
  have ha := on a ((h a).2 (Or.inl rfl)); have hb := on b ((h b).2 (Or.inr (Or.inl rfl))); have hc := on c ((h c).2 (Or.inr (Or.inr rfl)))
  congr 1; ext x
  rw [D.cone_max z0]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨by rintro rfl; rw [inner_zero_right] at h0; exact lt_irrefl _ h0, ?_⟩
    obtain ⟨i, α, β, γ, p1, p2, p3, e⟩ := D.fan f h1
    -- every corner is one of a, b, c
    set K : Set E := {x | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ x = α • D.p a + β • D.p b + γ • D.p c} with hK
    have ad : ∀ x ∈ K, ∀ y ∈ K, x + y ∈ K := by
      rintro _ ⟨a1, a2, a3, x1, x2, x3, rfl⟩ _ ⟨b1, b2, b3, y1, y2, y3, rfl⟩
      exact ⟨a1 + b1, a2 + b2, a3 + b3, by positivity, by positivity, by positivity, by module⟩
    have sm : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ K, t • x ∈ K := by
      rintro t ht _ ⟨a1, a2, a3, x1, x2, x3, rfl⟩
      exact ⟨t * a1, t * a2, t * a3, by positivity, by positivity, by positivity, by module⟩
    have q : ∀ i, D.q f i ∈ K := by
      intro i
      have := (h (D.c f i)).1 ((D.mem f _).2 ⟨i, rfl⟩)
      rcases this with k | k | k <;> rw [Frame.q, k]
      · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by simp⟩
      · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by simp⟩
      · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by simp⟩
    have zK : (0:E) ∈ K := ⟨0, 0, 0, le_rfl, le_rfl, le_rfl, by simp⟩
    have o : D.o f ∈ K := by
      rw [Frame.o]
      exact Finset.sum_induction _ (· ∈ K) (fun x y hx hy => ad x hx y hy) zK fun i _ => sm _ (by positivity) _ (q i)
    rw [e]; exact ad _ (ad _ (sm _ p1 _ o) _ (sm _ p2 _ (q _))) _ (sm _ p3 _ (q _))
  · rintro ⟨x0, α, β, γ, p1, p2, p3, rfl⟩
    simp only [inner_add_right, inner_smul_right, ha, hb, hc, mul_one]
    refine ⟨lt_of_le_of_ne (by positivity) fun k => x0 ?_, fun g => ?_⟩
    · have : α = 0 ∧ β = 0 ∧ γ = 0 := ⟨by linarith, by linarith, by linarith⟩
      rw [this.1, this.2.1, this.2.2]; simp
    · have := mul_le_mul_of_nonneg_left (D.le g a) p1
      have := mul_le_mul_of_nonneg_left (D.le g b) p2
      have := mul_le_mul_of_nonneg_left (D.le g c) p3
      linarith

/-! ### Interval evaluation of polynomials in a few numbers -/
inductive Ex
  | c (q : ℚ)
  | v (i : ℕ)
  | add (a b : Ex)
  | mul (a b : Ex)
  | neg (a : Ex)
noncomputable def Ex.ev (x : ℕ → ℝ) : Ex → ℝ
  | c q => q
  | v i => x i
  | add a b => a.ev x + b.ev x
  | mul a b => a.ev x * b.ev x
  | neg a => - a.ev x
def Ex.iv (l u : ℕ → ℚ) : Ex → ℚ × ℚ
  | c q => (q, q)
  | v i => (l i, u i)
  | add a b => ((a.iv l u).1 + (b.iv l u).1, (a.iv l u).2 + (b.iv l u).2)
  | mul a b => (Switch.lo4 (a.iv l u).1 (a.iv l u).2 (b.iv l u).1 (b.iv l u).2, Switch.hi4 (a.iv l u).1 (a.iv l u).2 (b.iv l u).1 (b.iv l u).2)
  | neg a => (-(a.iv l u).2, -(a.iv l u).1)
theorem Ex.sound {x : ℕ → ℝ} {l u : ℕ → ℚ} (h : ∀ i, (l i : ℝ) ≤ x i ∧ x i ≤ u i) : ∀ e : Ex, ((e.iv l u).1 : ℝ) ≤ e.ev x ∧ e.ev x ≤ (e.iv l u).2
  | c q => ⟨le_rfl, le_rfl⟩
  | v i => h i
  | add a b => by
    have := a.sound h; have := b.sound h
    simp only [iv, ev]; push_cast; constructor <;> linarith
  | mul a b => by
    have p := a.sound h; have q := b.sound h
    exact Switch.mul4 p.1 p.2 q.1 q.2
  | neg a => by
    have := a.sound h
    simp only [iv, ev]; push_cast; constructor <;> linarith

theorem arg_sub {x y x' y' : ℝ} (hy : 0 < y) (hy' : 0 < y') :
    Complex.arg ⟨x, y⟩ - Complex.arg ⟨x', y'⟩ = Complex.arg ⟨x * x' + y * y', y * x' - x * y'⟩ := by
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
  have e : (⟨x * x' + y * y', y * x' - x * y'⟩ : ℂ) = ((‖z‖ * ‖z'‖ : ℝ) : ℂ) *
      (Complex.cos ((z.arg - z'.arg : ℝ) : ℂ) + Complex.sin ((z.arg - z'.arg : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_sub, Real.sin_sub, Complex.cos_arg nz, Complex.cos_arg nz',
      Complex.sin_arg, Complex.sin_arg]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      field_simp; simp only [hz, hz']; ring
    · simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      field_simp; simp only [hz, hz']; ring
  rw [e, Complex.arg_mul_cos_add_sin_mul_I (by positivity) ⟨by linarith, by linarith⟩]

namespace Check
/-! ### Example 5.7: squares of circumradius 1 and 3 in planes at distance 1/2, turned by π/4.
Everything is multiplied by 164 and moved so that the centroid will be 0. Corner 2i is a_i, corner
2i+1 is b_i; the faces are T, B and then L_0, ..., L_7. -/

def frustumS : Uniform.Solid where
  corners := 8
  sizes := [3, 4]
  faces := [(4, 85), (4, 170), (3, 131), (3, 7), (3, 14), (3, 28), (3, 56), (3, 112), (3, 224), (3, 193)]
  star := []
  others := []
def frustumG : Geo where
  num := root2
  pts := [⟨[164, 0], [0, 0], [61, -6]⟩,
    ⟨[0, 246], [0, 246], [-21, -6]⟩,
    ⟨[0, 0], [164, 0], [61, -6]⟩,
    ⟨[0, -246], [0, 246], [-21, -6]⟩,
    ⟨[-164, 0], [0, 0], [61, -6]⟩,
    ⟨[0, -246], [0, -246], [-21, -6]⟩,
    ⟨[0, 0], [-164, 0], [61, -6]⟩,
    ⟨[0, 246], [0, -246], [-21, -6]⟩]
  cyc := [[0, 2, 4, 6], [7, 5, 3, 1], [1, 0, 7], [0, 1, 2], [3, 2, 1], [2, 3, 4], [5, 4, 3], [4, 5, 6], [7, 6, 5], [6, 7, 0]]
  nrm := [⟨[0, 0], [0, 0], [53792, 0]⟩,
    ⟨[0, 0], [0, 0], [-484128, 0]⟩,
    ⟨[0, 40344], [0, 0], [242064, -80688]⟩,
    ⟨[13448, 0], [13448, 0], [-26896, 80688]⟩,
    ⟨[0, 0], [0, 40344], [242064, -80688]⟩,
    ⟨[-13448, 0], [13448, 0], [-26896, 80688]⟩,
    ⟨[0, -40344], [0, 0], [242064, -80688]⟩,
    ⟨[-13448, 0], [-13448, 0], [-26896, 80688]⟩,
    ⟨[0, 0], [0, -40344], [242064, -80688]⟩,
    ⟨[13448, 0], [-13448, 0], [-26896, 80688]⟩]
  off := [[3281312, -322752], [10166688, 2904768], [15734160, 242064], [-403440, 5083344], [15734160, 242064], [-403440, 5083344], [15734160, 242064], [-403440, 5083344], [15734160, 242064], [-403440, 5083344]]

/-- centre sum of a face, determinant, and the vectors of the centroid formula -/
def ctr (G : Geo) (f : ℕ) : Pt := sum ((G.cyc.getD f []).map fun v => G.pts.getD v default)
def cor (G : Geo) (f i : ℕ) : Pt := G.pts.getD (at' (G.cyc.getD f []) i) default
def detL (red : List ℤ) (a b c : Pt) : List ℤ :=
  add (add (mul red (sub (mul red a.y b.z) (mul red a.z b.y)) c.x) (mul red (sub (mul red a.z b.x) (mul red a.x b.z)) c.y))
    (mul red (sub (mul red a.x b.y) (mul red a.y b.x)) c.z)
def scale (red : List ℤ) (c : List ℤ) (p : Pt) : Pt := ⟨mul red c p.x, mul red c p.y, mul red c p.z⟩
def term (G : Geo) (n f i : ℕ) : Pt :=
  let a := ctr G f; let b := cor G f i; let c := cor G f ((i + 1) % n)
  scale G.num.red (smul (144 / (n * n) : ℕ) (detL G.num.red a b c)) ⟨add a.x (smul n (add b.x c.x)), add a.y (smul n (add b.y c.y)), add a.z (smul n (add b.z c.z))⟩
def cenOk (S : Uniform.Solid) (G : Geo) : Bool :=
  let ns := fun f => (S.faces.getD f (0, 0)).1
  (List.range S.faces.length).all (fun f => 144 % (ns f * ns f) == 0 &&
    (List.range (ns f)).all fun i => isPos G.num (detL G.num.red (ctr G f) (cor G f i) (cor G f ((i + 1) % ns f)))) &&
  let t := sum ((List.range S.faces.length).map fun f => sum ((List.range (ns f)).map fun i => term G (ns f) f i))
  isZero t.x && isZero t.y && isZero t.z

variable {α : ℝ}
theorem ev_detL {N : Num} (h : N.Ok α) (a b c : Pt) : ev α (detL N.red a b c) = det (a.ev α) (b.ev α) (c.ev α) := by
  rw [det, cr_inn]; simp only [detL, ev_add, ev_sub, ev_mul h]; simp [Pt.ev]
theorem ev_scale {N : Num} (h : N.Ok α) (c : List ℤ) (p : Pt) : (scale N.red c p).ev α = ev α c • p.ev α := by
  ext i; fin_cases i <;> simp [Pt.ev, scale, ev_mul h]

theorem sum_val {m : ℕ} (φ : ℕ → E) : ∑ i : ZMod (m + 3), φ i.val = ((List.range (m + 3)).map φ).sum := by
  have : ∑ i : ZMod (m + 3), φ i.val = ∑ i : Fin (m + 3), φ i := rfl
  rw [this, Fin.sum_univ_eq_sum_range]; rfl

theorem corner_val {S : Uniform.Solid} {G : Geo} {D : Frame (inc S)} (g : Good S G α D) (f : Fin S.faces.length) (i) :
    D.q f i = (cor G f i.val).ev α ∧ D.q f (i + 1) = (cor G f ((i.val + 1) % (S.faces[f]).1)).ev α := by
  have sv : (i + 1).val = (i.val + 1) % (S.faces[f]).1 := (succ_val i).trans (congrArg (fun m => (i.val + 1) % m) (g.k f))
  constructor
  · rw [Frame.q, g.p, g.c]; rfl
  · rw [Frame.q, g.p, g.c, sv]; rfl

theorem centre_val {S : Uniform.Solid} {G : Geo} {D : Frame (inc S)} (g : Good S G α D) (h0 : frameOk S G = true) (f : Fin S.faces.length) :
    D.o f = ((D.k f + 3 : ℕ) : ℝ)⁻¹ • (ctr G f).ev α := by
  have len : (G.cyc.getD f []).length = D.k f + 3 := by
    rw [g.k f]
    have := h0
    simp only [frameOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at this
    have := this.1.2 f f.2
    simp only [faceOk, Bool.and_eq_true, beq_iff_eq] at this
    rw [List.getD_eq_getElem _ _ f.2] at this
    exact this.1.1.1.1.1.1.1
  rw [Frame.o, ← Finset.smul_sum, ctr, ev_sum, List.map_map]
  congr 1
  rw [Finset.sum_congr rfl fun i _ => (corner_val g f i).1]
  rw [sum_val (fun i => (cor G f i).ev α), ← len]
  congr 1
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    have hn : n < (G.cyc.getD f []).length := by simpa using h1
    simp only [List.getElem_map, List.getElem_range, Function.comp, cor, at']
    rw [List.getD_eq_getElem (l := G.cyc.getD f []) _ hn]

theorem centroid_of {S : Uniform.Solid} {G : Geo} {D : Frame (inc S)} (hN : G.num.Ok α) (g : Good S G α D) (h0 : frameOk S G = true)
    (h : cenOk S G = true) [Nonempty (Fin S.faces.length)] (z0 : (0:E) ∈ convexHull ℝ (range D.p)) : (D.real z0).centroid = 0 := by
  simp only [cenOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨h1, ⟨tx, ty⟩, tz⟩ := h
  refine D.centroid_tet z0 ?_
  have piece : ∀ (f : Fin S.faces.length) i, |det (D.o f) (D.q f i) (D.q f (i + 1))| • (D.o f + D.q f i + D.q f (i + 1)) =
      (144:ℝ)⁻¹ • (term G (S.faces[f]).1 f i.val).ev α := by
    intro f i
    have vl : i.val < (S.faces[f]).1 := lt_of_lt_of_eq (ZMod.val_lt i) (g.k f)
    obtain ⟨m1, m2⟩ := h1 f f.2
    rw [List.getD_eq_getElem _ _ f.2] at m1 m2
    have pos := ev_pos hN (m2 i.val vl)
    rw [ev_detL hN] at pos
    set n := (S.faces[f]).1 with hn
    have n3 : (0:ℝ) < n := by rw [hn, ← g.k f]; positivity
    have c1 := (corner_val g f i).1
    have c2 : D.q f (i + 1) = (cor G f ((i.val + 1) % n)).ev α := (corner_val g f i).2
    have ce := centre_val g h0 f
    rw [g.k f] at ce
    have ce : D.o f = (n:ℝ)⁻¹ • (ctr G f).ev α := ce
    have pos : 0 < det ((ctr G f).ev α) (D.q f i) (D.q f (i + 1)) := by rw [c1, c2]; exact pos
    have d : det (D.o f) (D.q f i) (D.q f (i + 1)) = (n:ℝ)⁻¹ * det ((ctr G f).ev α) (D.q f i) (D.q f (i + 1)) := by
      rw [ce, det, det, cr_inn, cr_inn]; simp only [PiLp.smul_apply, smul_eq_mul]; ring
    rw [d, abs_of_pos (mul_pos (inv_pos.2 n3) pos), ce, term, ev_scale hN, ev_smul, ev_detL hN]
    have last : Pt.ev α ⟨add (ctr G f).x (smul n (add (cor G f i.val).x (cor G f ((i.val + 1) % n)).x)),
        add (ctr G f).y (smul n (add (cor G f i.val).y (cor G f ((i.val + 1) % n)).y)),
        add (ctr G f).z (smul n (add (cor G f i.val).z (cor G f ((i.val + 1) % n)).z))⟩ =
        (ctr G f).ev α + (n:ℝ) • (D.q f i + D.q f (i + 1)) := by
      rw [c1, c2]; ext j; fin_cases j <;> simp [Pt.ev, ev_add, ev_smul] <;> ring
    have q : ((144 / (n * n) : ℕ) : ℝ) = 144 / (n * n) := by
      have m1' : n * n ∣ 144 := Nat.dvd_of_mod_eq_zero m1
      have n9 : ((n * n : ℕ) : ℝ) ≠ 0 := by push_cast; positivity
      rw [Nat.cast_div m1' n9]; push_cast; rfl
    rw [last, ← c1, ← c2]
    rw [Int.cast_natCast, q]
    generalize det ((ctr G f).ev α) (D.q f i) (D.q f (i + 1)) = δ
    ext j
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp; ring
  rw [Fintype.sum_sigma]
  have row : ∀ f : Fin S.faces.length, ∑ i, |det (D.o f) (D.q f i) (D.q f (i + 1))| • (D.o f + D.q f i + D.q f (i + 1)) =
      (144:ℝ)⁻¹ • (sum ((List.range (S.faces[f]).1).map fun i => term G (S.faces[f]).1 f i)).ev α := by
    intro f
    rw [Finset.sum_congr rfl fun i _ => piece f i, ← Finset.smul_sum, sum_val (fun i => (term G (S.faces[f]).1 f i).ev α), ev_sum,
      List.map_map, g.k f]; rfl
  rw [Finset.sum_congr rfl fun f _ => row f, ← Finset.smul_sum]
  have tot : ∑ f : Fin S.faces.length, (sum ((List.range (S.faces[f]).1).map fun i => term G (S.faces[f]).1 f i)).ev α =
      (sum ((List.range S.faces.length).map fun f => sum ((List.range (S.faces.getD f (0, 0)).1).map fun i => term G (S.faces.getD f (0, 0)).1 f i))).ev α := by
    rw [ev_sum, List.map_map, ← List.sum_ofFn]
    congr 1
    apply List.ext_getElem
    · simp
    · intro n h1 h2
      simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, Function.comp]
      rw [List.getD_eq_getElem _ _ (by simpa using h1)]; rfl
  rw [tot]
  have : Pt.ev α (sum ((List.range S.faces.length).map fun f => sum ((List.range (S.faces.getD f (0, 0)).1).map fun i => term G (S.faces.getD f (0, 0)).1 f i))) = 0 := by
    ext j; fin_cases j
    · exact ev_zero tx
    · exact ev_zero ty
    · exact ev_zero tz
  rw [this, smul_zero]

/-! ### The numbers of Example 5.7 -/
namespace Frustum
noncomputable def x : ℝ := √2
noncomputable def zt : ℝ := 61 - 6 * x
noncomputable def y : ℝ := 21 + 6 * x
noncomputable def p : ℝ := √(26896 + zt ^ 2)
noncomputable def q : ℝ := √(242064 + y ^ 2)
noncomputable def g : ℝ := 40344 * x - zt * y
theorem x2 : x ^ 2 = 2 := Real.sq_sqrt (by norm_num)
theorem p2 : p ^ 2 = 26896 + zt ^ 2 := Real.sq_sqrt (by positivity)
theorem q2 : q ^ 2 = 242064 + y ^ 2 := Real.sq_sqrt (by positivity)

theorem bx : (1.41421356 : ℝ) ≤ x ∧ x ≤ 1.41421357 :=
  ⟨Real.le_sqrt' (by norm_num) |>.2 (by norm_num), Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩⟩
theorem bp : (172.2027747 : ℝ) ≤ p ∧ p ≤ 172.2027751 := by
  obtain ⟨a, b⟩ := bx
  constructor
  · refine (Real.le_sqrt' (by norm_num)).2 ?_
    have : (52.51471858 : ℝ) ≤ zt := by unfold zt; linarith
    nlinarith
  · refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    have h1 : zt ≤ (52.51471864 : ℝ) := by unfold zt; linarith
    have h2 : (0:ℝ) ≤ zt := by unfold zt; linarith
    nlinarith
theorem bq : (492.8827260 : ℝ) ≤ q ∧ q ≤ 492.8827264 := by
  obtain ⟨a, b⟩ := bx
  constructor
  · refine (Real.le_sqrt' (by norm_num)).2 ?_
    have : (29.48528136 : ℝ) ≤ y := by unfold y; linarith
    nlinarith
  · refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    have h1 : y ≤ (29.48528142 : ℝ) := by unfold y; linarith
    have h2 : (0:ℝ) ≤ y := by unfold y; linarith
    nlinarith

/-- x, p, q as the variables 0, 1, 2 -/
noncomputable def vals : ℕ → ℝ | 0 => x | 1 => p | 2 => q | _ => 0
def lo : ℕ → ℚ | 0 => 1.41421356 | 1 => 172.2027747 | 2 => 492.8827260 | _ => 0
def hi : ℕ → ℚ | 0 => 1.41421357 | 1 => 172.2027751 | 2 => 492.8827264 | _ => 0
theorem vals_ok : ∀ i, (lo i : ℝ) ≤ vals i ∧ vals i ≤ hi i
  | 0 => by have := bx; simp only [lo, hi, vals]; push_cast; exact this
  | 1 => by have := bp; simp only [lo, hi, vals]; push_cast; exact this
  | 2 => by have := bq; simp only [lo, hi, vals]; push_cast; exact this
  | _ + 3 => by simp [lo, hi, vals]

def eZ : Ex := Ex.add (Ex.c 61) (Ex.mul (Ex.c (-6)) (Ex.v 0))
def eY : Ex := Ex.add (Ex.c 21) (Ex.mul (Ex.c 6) (Ex.v 0))
def eG : Ex := Ex.add (Ex.mul (Ex.c 40344) (Ex.v 0)) (Ex.neg (Ex.mul eZ eY))
/-- N and D of a quarter of T, a quarter of B, of U and of D -/
noncomputable def nT : ℝ := 26896 * zt
noncomputable def dT : ℝ := zt * p ^ 2 + 2 * zt ^ 2 * p + zt ^ 3
noncomputable def nB : ℝ := 242064 * y
noncomputable def dB : ℝ := y * q ^ 2 + 2 * y ^ 2 * q + y ^ 3
noncomputable def nU : ℝ := 80688 * x * zt + 26896 * y
noncomputable def dU : ℝ := p ^ 2 * q + 2 * g * p + zt ^ 2 * q
noncomputable def nD : ℝ := 242064 * zt + 80688 * x * y
noncomputable def dD : ℝ := p * q ^ 2 + 2 * g * q + y ^ 2 * p
def sq (a : Ex) : Ex := Ex.mul a a
def eNT : Ex := Ex.mul (Ex.c 26896) eZ
def eDT : Ex := Ex.add (Ex.add (Ex.mul eZ (sq (Ex.v 1))) (Ex.mul (Ex.c 2) (Ex.mul (sq eZ) (Ex.v 1)))) (Ex.mul eZ (sq eZ))
def eNB : Ex := Ex.mul (Ex.c 242064) eY
def eDB : Ex := Ex.add (Ex.add (Ex.mul eY (sq (Ex.v 2))) (Ex.mul (Ex.c 2) (Ex.mul (sq eY) (Ex.v 2)))) (Ex.mul eY (sq eY))
def eNU : Ex := Ex.add (Ex.mul (Ex.c 80688) (Ex.mul (Ex.v 0) eZ)) (Ex.mul (Ex.c 26896) eY)
def eDU : Ex := Ex.add (Ex.add (Ex.mul (sq (Ex.v 1)) (Ex.v 2)) (Ex.mul (Ex.c 2) (Ex.mul eG (Ex.v 1)))) (Ex.mul (sq eZ) (Ex.v 2))
def eND : Ex := Ex.add (Ex.mul (Ex.c 242064) eZ) (Ex.mul (Ex.c 80688) (Ex.mul (Ex.v 0) eY))
def eDD : Ex := Ex.add (Ex.add (Ex.mul (Ex.v 1) (sq (Ex.v 2))) (Ex.mul (Ex.c 2) (Ex.mul eG (Ex.v 2)))) (Ex.mul (sq eY) (Ex.v 1))
def im (n d n' d' : Ex) : Ex := Ex.add (Ex.mul n d') (Ex.neg (Ex.mul d n'))
def re (n d n' d' : Ex) : Ex := Ex.add (Ex.mul d d') (Ex.mul n n')

theorem pos_of (e : Ex) (h : 0 < (e.iv lo hi).1) : 0 < e.ev vals := by
  have := (e.sound vals_ok).1
  have h : (0:ℝ) < ((e.iv lo hi).1 : ℝ) := by exact_mod_cast h
  linarith

theorem evs : eNT.ev vals = nT ∧ eDT.ev vals = dT ∧ eNB.ev vals = nB ∧ eDB.ev vals = dB ∧ eNU.ev vals = nU ∧ eDU.ev vals = dU ∧
    eND.ev vals = nD ∧ eDD.ev vals = dD := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [eNT, eDT, eNB, eDB, eNU, eDU, eND, eDD, sq, eG, eZ, eY, Ex.ev, vals, nT, dT, nB, dB, nU, dU, nD, dD, g, zt, y] <;> push_cast <;> ring

theorem n_pos : 0 < nT ∧ 0 < nB ∧ 0 < nU ∧ 0 < nD := by
  obtain ⟨a, -, b, -, c, -, d, -⟩ := evs
  rw [← a, ← b, ← c, ← d]
  exact ⟨pos_of _ (by decide +kernel), pos_of _ (by decide +kernel), pos_of _ (by decide +kernel), pos_of _ (by decide +kernel)⟩

/-- the comparison of the angles: B against T, U against D, and the first difference is the larger -/
theorem angles : Complex.arg ⟨dT, nT⟩ < Complex.arg ⟨dB, nB⟩ ∧ Complex.arg ⟨dD, nD⟩ < Complex.arg ⟨dU, nU⟩ ∧
    Complex.arg ⟨dU, nU⟩ - Complex.arg ⟨dD, nD⟩ < Complex.arg ⟨dB, nB⟩ - Complex.arg ⟨dT, nT⟩ := by
  obtain ⟨p1, p2, p3, p4⟩ := n_pos
  obtain ⟨a, a', b, b', c, c', d, d'⟩ := evs
  have i1 : 0 < nB * dT - dB * nT := by
    have := pos_of (im eNB eDB eNT eDT) (by decide +kernel)
    simp only [im, Ex.ev, a, a', b, b'] at this; linarith
  have i2 : 0 < nU * dD - dU * nD := by
    have := pos_of (im eNU eDU eND eDD) (by decide +kernel)
    simp only [im, Ex.ev, c, c', d, d'] at this; linarith
  refine ⟨(Switch.arg_cmp p2 p1).2 (by linarith), (Switch.arg_cmp p3 p4).2 (by linarith), ?_⟩
  rw [arg_sub p3 p4, arg_sub p2 p1, Switch.arg_cmp i1 i2]
  have := pos_of (.add (.mul (im eNB eDB eNT eDT) (re eNU eDU eND eDD)) (.neg (.mul (im eNU eDU eND eDD) (re eNB eDB eNT eDT)))) (by decide +kernel)
  simp only [im, re, Ex.ev, a, a', b, b', c, c', d, d'] at this; linarith

/-- the angles, with proved bounds -/
theorem decimals : (0.31155 < 4 * (2 * Complex.arg ⟨dT, nT⟩ / (4 * π)) ∧ 4 * (2 * Complex.arg ⟨dT, nT⟩ / (4 * π)) < 0.31157) ∧
    (0.46195 < 4 * (2 * Complex.arg ⟨dB, nB⟩ / (4 * π)) ∧ 4 * (2 * Complex.arg ⟨dB, nB⟩ / (4 * π)) < 0.46197) ∧
    (0.030398 < 2 * Complex.arg ⟨dU, nU⟩ / (4 * π) ∧ 2 * Complex.arg ⟨dU, nU⟩ / (4 * π) < 0.030401) ∧
    0.026218 < 2 * Complex.arg ⟨dD, nD⟩ / (4 * π) ∧ 2 * Complex.arg ⟨dD, nD⟩ / (4 * π) < 0.026221 := by
  obtain ⟨a, a', b, b', c, c', d, d'⟩ := evs
  have k : ∀ (n d : Ex) (a b : ℚ), Trig.argOk (n.iv lo hi).1 (n.iv lo hi).2 (d.iv lo hi).1 (d.iv lo hi).2 a b = true →
      ((a / (2 * Trig.piH) : ℚ) : ℝ) ≤ 2 * Complex.arg ⟨d.ev vals, n.ev vals⟩ / (4 * π) ∧
      2 * Complex.arg ⟨d.ev vals, n.ev vals⟩ / (4 * π) ≤ ((b / (2 * Trig.piL) : ℚ) : ℝ) := fun n d a b h =>
    Trig.weight_bd h (n.sound vals_ok).1 (n.sound vals_ok).2 (d.sound vals_ok).1 (d.sound vals_ok).2
  obtain ⟨t1, t2⟩ := k eNT eDT (489395/1000000) (489401/1000000) (by decide +kernel)
  obtain ⟨b1, b2⟩ := k eNB eDB (725644/1000000) (725650/1000000) (by decide +kernel)
  obtain ⟨u1, u2⟩ := k eNU eDU (191003/1000000) (191009/1000000) (by decide +kernel)
  obtain ⟨d1, d2⟩ := k eND eDD (164741/1000000) (164747/1000000) (by decide +kernel)
  rw [a, a'] at t1 t2; rw [b, b'] at b1 b2; rw [c, c'] at u1 u2; rw [d, d'] at d1 d2
  norm_num [Trig.piL, Trig.piH] at t1 t2 b1 b2 u1 u2 d1 d2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- the corners -/
noncomputable def P (v : ℕ) : E := (frustumG.pts.getD v default).ev x
theorem P_eq : P 0 = !₂[164, 0, zt] ∧ P 1 = !₂[246 * x, 246 * x, -y] ∧ P 2 = !₂[0, 164, zt] ∧ P 3 = !₂[-246 * x, 246 * x, -y] ∧
    P 4 = !₂[-164, 0, zt] ∧ P 5 = !₂[-246 * x, -246 * x, -y] ∧ P 6 = !₂[0, -164, zt] ∧ P 7 = !₂[246 * x, -246 * x, -y] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i; fin_cases i <;> simp [P, frustumG, Pt.ev, ev, zt, y] <;> ring)

theorem nrm {v : E} {s : ℝ} (hs : 0 ≤ s) (h : ⟪v, v⟫ = s ^ 2) : ‖v‖ = s := by
  rw [real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) hs).1 h
theorem p0 : 0 ≤ p := Real.sqrt_nonneg _
theorem q0 : 0 ≤ q := Real.sqrt_nonneg _
theorem norms : ‖P 0‖ = p ∧ ‖P 1‖ = q ∧ ‖P 2‖ = p ∧ ‖P 3‖ = q ∧ ‖P 4‖ = p ∧ ‖P 5‖ = q ∧ ‖P 6‖ = p ∧ ‖P 7‖ = q := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := P_eq
  have a := x2; have b := p2; have c := q2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine nrm p0 ?_; rw [h0, inn, b]; simp; ring
  · refine nrm q0 ?_; rw [h1, inn, c]; simp; linear_combination 121032 * a
  · refine nrm p0 ?_; rw [h2, inn, b]; simp; ring
  · refine nrm q0 ?_; rw [h3, inn, c]; simp; linear_combination 121032 * a
  · refine nrm p0 ?_; rw [h4, inn, b]; simp; ring
  · refine nrm q0 ?_; rw [h5, inn, c]; simp; linear_combination 121032 * a
  · refine nrm p0 ?_; rw [h6, inn, b]; simp; ring
  · refine nrm q0 ?_; rw [h7, inn, c]; simp; linear_combination 121032 * a

theorem of_vals {r s t : E} {n d : ℝ} (hn : 0 < n) (h1 : det r s t = n ∨ det r s t = -n) (h2 : den r s t = d) :
    ang (cone3 r s t) = 2 * Complex.arg ⟨d, n⟩ / (4 * π) := by
  have : |det r s t| = n := by rcases h1 with h | h <;> rw [h]; exact abs_of_pos hn; rw [abs_neg, abs_of_pos hn]
  rw [solid_angle (by rcases h1 with h | h <;> rw [h] <;> linarith), this, h2]

/-- the eight lateral triangles -/
theorem sides : (∀ t ∈ [(7, 0, 1), (1, 2, 3), (3, 4, 5), (5, 6, 7)], ang (cone3 (P t.1) (P t.2.1) (P t.2.2)) = 2 * Complex.arg ⟨dD, nD⟩ / (4 * π)) ∧
    ∀ t ∈ [(0, 1, 2), (2, 3, 4), (4, 5, 6), (6, 7, 0)], ang (cone3 (P t.1) (P t.2.1) (P t.2.2)) = 2 * Complex.arg ⟨dU, nU⟩ / (4 * π) := by
  obtain ⟨-, -, u, d⟩ := n_pos
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := P_eq
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7⟩ := norms
  have a := x2
  constructor
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> refine of_vals d ?_ ?_
    all_goals first
      | (rw [den]; simp only [n0, n1, n2, n3, n4, n5, n6, n7]; simp only [h0, h1, h2, h3, h4, h5, h6, h7, inn, dD, g]; simp; ring)
      | (simp only [det, cr_inn, h0, h1, h2, h3, h4, h5, h6, h7, nD]; simp
         first | (left; linear_combination (60516 * zt) * a) | (right; linear_combination (-60516 * zt) * a)
               | (left; linear_combination (-60516 * zt) * a) | (right; linear_combination (60516 * zt) * a)
               | (left; linear_combination (121032 * zt) * a) | (right; linear_combination (-121032 * zt) * a)
               | (left; linear_combination (-121032 * zt) * a) | (right; linear_combination (121032 * zt) * a)
               | (left; ring_nf; done) | (right; ring_nf; done))
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> refine of_vals u ?_ ?_
    all_goals first
      | (rw [den]; simp only [n0, n1, n2, n3, n4, n5, n6, n7]; simp only [h0, h1, h2, h3, h4, h5, h6, h7, inn, dU, g]; simp; ring)
      | (simp only [det, cr_inn, h0, h1, h2, h3, h4, h5, h6, h7, nU]; simp
         first | (left; ring) | (right; ring))

/-- faces and corners of the paper's 4-antiprism, in the order used here -/
def eF : ZMod 2 ⊕ ZMod (2 * 4) ≃ Fin frustumS.faces.length := (finSumFinEquiv : Fin 2 ⊕ Fin 8 ≃ Fin 10)
def eV : ZMod (2 * 4) ≃ Fin frustumS.corners := Equiv.refl (Fin 8)
theorem size4 : ∀ f : Fin frustumS.faces.length, (f:ℕ) < 2 → (frustumS.faces[f]).1 = 4 := by decide
theorem size3 : ∀ f : Fin frustumS.faces.length, 2 ≤ (f:ℕ) → (frustumS.faces[f]).1 = 3 := by decide
theorem same : ∀ f v, Antiprisms.inc 4 f v ↔ inc frustumS (eF f) (eV v) := by decide +kernel

theorem star4 : ∀ v : ZMod (2 * 4), Realize.star (Antiprisms.inc 4) v =
    {.inl (ZMod.castHom (Dvd.intro 4 rfl : 2 ∣ 2 * 4) (ZMod 2) v), .inr (v - 1), .inr v, .inr (v + 1)} := by decide +kernel
theorem star4_one : Realize.star (Antiprisms.inc 4) (1 : ZMod (2 * 4)) = {.inl 1, .inr 0, .inr 1, .inr 2} := by decide +kernel
theorem star4_ne : ∀ v : ZMod (2 * 4), v - 1 ≠ v ∧ v - 1 ≠ v + 1 ∧ v ≠ v + 1 := by decide +kernel
theorem star4_par : ∀ v : ZMod (2 * 4),
    (ZMod.castHom (Dvd.intro 4 rfl : 2 ∣ 2 * 4) (ZMod 2) v = 0 ∧ ZMod.castHom (Dvd.intro 4 rfl : 2 ∣ 2 * 4) (ZMod 2) (v - 1) ≠ 0 ∧ ZMod.castHom (Dvd.intro 4 rfl : 2 ∣ 2 * 4) (ZMod 2) (v + 1) ≠ 0) ∨
    (ZMod.castHom (Dvd.intro 4 rfl : 2 ∣ 2 * 4) (ZMod 2) v = 1 ∧ ZMod.castHom (Dvd.intro 4 rfl : 2 ∣ 2 * 4) (ZMod 2) (v - 1) = 0 ∧ ZMod.castHom (Dvd.intro 4 rfl : 2 ∣ 2 * 4) (ZMod 2) (v + 1) = 0) := by decide +kernel

/-- **Example 5.7, proved.** The convex hull of a square of circumradius 1 and a square of circumradius 3,
in planes at distance 1/2 and turned by π/4 (here enlarged 164 times), is a 4-antiprism; its centroid is at
height (21 + 6√2)/164 above the large square. With the solid-angle weights no star is optimal, and the gap
between the best family and the best star is u - d. -/
theorem example_5_7 : ∃ (R : Realization (Antiprisms.inc 4)) (u d : ℝ),
    (∀ v : Fin 8, R.p v = P v) ∧ R.centroid = 0 ∧
    (∀ c, R.weight (.inr c) = if ZMod.castHom (Dvd.intro 4 rfl) (ZMod 2) c = 0 then d else u) ∧
    R.weight (.inl 0) < R.weight (.inl 1) ∧ d < u ∧ u - d < R.weight (.inl 1) - R.weight (.inl 0) ∧
    (∀ v, ¬ Optimal (Antiprisms.inc 4) R.weight (Realize.star (Antiprisms.inc 4) v)) ∧
    (∀ M S, IsGreatest {x | ∃ A, Intersecting (Antiprisms.inc 4) A ∧ x = wt R.weight A} M →
      IsGreatest {x | ∃ v, x = wt R.weight (Realize.star (Antiprisms.inc 4) v)} S → M - S = u - d ∧
        |M - 0.5490| ≤ 0.00005 ∧ |S - 0.5448| ≤ 0.00005 ∧ |M - S - 0.0042| ≤ 0.00005) ∧
    |R.weight (.inl 0) - 0.3116| ≤ 0.00005 ∧ |R.weight (.inl 1) - 0.4620| ≤ 0.00005 ∧
    |u - 0.0304| ≤ 0.00005 ∧ |d - 0.0262| ≤ 0.00005 := by
  have fo : frameOk frustumS frustumG = true := by decide +kernel
  obtain ⟨D, g⟩ := frame_of (G := frustumG) root2_ok fo
  haveI : Nonempty (Fin frustumS.faces.length) := ⟨⟨0, by decide⟩⟩
  have pv : ∀ v : Fin frustumS.corners, D.p v = P v := g.p
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := P_eq
  obtain ⟨bl, bu⟩ := bx
  have zt0 : 0 < zt := by unfold zt; linarith
  have y0 : 0 < y := by unfold y; linarith
  have z0 : (0:E) ∈ convexHull ℝ (range D.p) := by
    have m : ∀ v : ℕ, (hv : v < 8) → P v ∈ convexHull ℝ (range D.p) := fun v hv => by
      have := D.p_hull ⟨v, hv⟩; rwa [pv] at this
    have K := convex_convexHull ℝ (range D.p)
    have a := K (m 0 (by omega)) (m 4 (by omega)) (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
    have b := K (m 1 (by omega)) (m 5 (by omega)) (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
    have s : 0 < y + zt := by positivity
    have := K a b (a := y / (y + zt)) (b := zt / (y + zt)) (by positivity) (by positivity) (by field_simp)
    convert this using 1
    rw [h0, h4, h1, h5]
    ext i; fin_cases i <;> simp <;> field_simp <;> ring
  have cen : (D.real z0).centroid = 0 := centroid_of root2_ok g fo (by decide +kernel) z0
  -- the bases, cut into four triangles
  have base : ∀ (f : Fin frustumS.faces.length) (n d : ℝ), 0 < n → D.k f = 1 →
      (∀ i, det (D.o f) (D.q f i) (D.q f (i + 1)) = n ∨ det (D.o f) (D.q f i) (D.q f (i + 1)) = -n) →
      (∀ i, den (D.o f) (D.q f i) (D.q f (i + 1)) = d) → (D.real z0).solid 0 f = 4 * (2 * Complex.arg ⟨d, n⟩ / (4 * π)) := by
    intro f n d hn hk a b
    rw [D.solid_fan z0, Finset.sum_congr rfl fun i _ => of_vals hn (a i) (b i), Finset.sum_const, Finset.card_univ, ZMod.card, hk]
    simp
  have k1 : ∀ f : Fin frustumS.faces.length, (f:ℕ) < 2 → D.k f = 1 := fun f hf => by
    have := g.k f
    have e := size4 f hf
    omega
  have k0 : ∀ f : Fin frustumS.faces.length, 2 ≤ (f:ℕ) → D.k f = 0 := fun f hf => by
    have := g.k f
    have e := size3 f hf
    omega
  obtain ⟨nT0, nB0, nU0, nD0⟩ := n_pos
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7⟩ := norms
  have hx2 := x2; have hp2 := p2; have hq2 := q2
  have corners : ∀ (f : Fin frustumS.faces.length) (hf : (f:ℕ) < 2) (i : ZMod (D.k f + 3)), ∃ j < 4,
      D.q f i = P (at' (frustumG.cyc.getD f []) j) ∧ D.q f (i + 1) = P (at' (frustumG.cyc.getD f []) ((j + 1) % 4)) := by
    intro f hf i
    have e := size4 f hf
    obtain ⟨a, b⟩ := corner_val g f i
    refine ⟨i.val, lt_of_lt_of_eq (ZMod.val_lt i) (by rw [k1 f hf]), a, ?_⟩
    rw [b, e]; rfl
  have oT : D.o ⟨0, by decide⟩ = !₂[0, 0, zt] := by
    rw [centre_val g fo, k1 _ (by decide), ctr, ev_sum]
    change ((1 + 3 : ℕ) : ℝ)⁻¹ • (P 0 + (P 2 + (P 4 + (P 6 + 0)))) = _
    rw [h0, h2, h4, h6]; ext i; fin_cases i <;> simp <;> ring
  have oB : D.o ⟨1, by decide⟩ = !₂[0, 0, -y] := by
    rw [centre_val g fo, k1 _ (by decide), ctr, ev_sum]
    change ((1 + 3 : ℕ) : ℝ)⁻¹ • (P 7 + (P 5 + (P 3 + (P 1 + 0)))) = _
    rw [h7, h5, h3, h1]; ext i; fin_cases i <;> simp <;> ring
  have noT : ‖(!₂[0, 0, zt] : E)‖ = zt := nrm zt0.le (by rw [inn]; simp; ring)
  have noB : ‖(!₂[0, 0, -y] : E)‖ = y := nrm y0.le (by rw [inn]; simp; ring)
  have wT : (D.real z0).solid 0 ⟨0, by decide⟩ = 4 * (2 * Complex.arg ⟨dT, nT⟩ / (4 * π)) := by
    refine base _ _ _ nT0 (k1 _ (by decide)) (fun i => ?_) (fun i => ?_)
    · obtain ⟨j, hj, a, b⟩ := corners ⟨0, by decide⟩ (by decide) i
      rw [a, b, oT]
      interval_cases j <;> simp only [frustumG, at', List.getD_cons_zero, List.getD_cons_succ] <;> norm_num <;>
        simp only [det, cr_inn, h0, h2, h4, h6, nT] <;> simp <;> first | (left; ring) | (right; ring)
    · obtain ⟨j, hj, a, b⟩ := corners ⟨0, by decide⟩ (by decide) i
      rw [a, b, oT]
      interval_cases j <;> simp only [frustumG, at', List.getD_cons_zero, List.getD_cons_succ] <;> norm_num <;>
        rw [den] <;> simp only [noT, m0, m2, m4, m6] <;> simp only [h0, h2, h4, h6, inn, dT] <;> simp <;> ring
  have wB : (D.real z0).solid 0 ⟨1, by decide⟩ = 4 * (2 * Complex.arg ⟨dB, nB⟩ / (4 * π)) := by
    refine base _ _ _ nB0 (k1 _ (by decide)) (fun i => ?_) (fun i => ?_)
    · obtain ⟨j, hj, a, b⟩ := corners ⟨1, by decide⟩ (by decide) i
      rw [a, b, oB]
      interval_cases j <;> simp only [frustumG, at', List.getD_cons_zero, List.getD_cons_succ] <;> norm_num <;>
        simp only [det, cr_inn, h1, h3, h5, h7, nB] <;> simp <;>
        first
          | (left; linear_combination (121032 * y) * hx2)
          | (right; linear_combination (-121032 * y) * hx2)
          | (left; linear_combination (-121032 * y) * hx2)
          | (right; linear_combination (121032 * y) * hx2)
    · obtain ⟨j, hj, a, b⟩ := corners ⟨1, by decide⟩ (by decide) i
      rw [a, b, oB]
      interval_cases j <;> simp only [frustumG, at', List.getD_cons_zero, List.getD_cons_succ] <;> norm_num <;>
        rw [den] <;> simp only [noB, m1, m3, m5, m7] <;> simp only [h1, h3, h5, h7, inn, dB] <;> simp <;> ring
  obtain ⟨sD, sU⟩ := sides
  have tri : ∀ (f : Fin frustumS.faces.length) (a b c : Fin frustumS.corners), 2 ≤ (f:ℕ) → (∀ v, inc frustumS f v ↔ v = a ∨ v = b ∨ v = c) →
      (D.real z0).solid 0 f = ang (cone3 (P a) (P b) (P c)) := fun f a b c hf h => by
    rw [D.tri z0 f a b c h (k0 f hf), pv, pv, pv]
  set u := 2 * Complex.arg ⟨dU, nU⟩ / (4 * π) with hu
  set d := 2 * Complex.arg ⟨dD, nD⟩ / (4 * π) with hd
  have pp := Real.pi_pos
  obtain ⟨c1, c2, c3⟩ := angles
  set R := (D.real z0).rename eF eV same with hR
  have wR : ∀ f, R.weight f = (D.real z0).solid 0 (eF f) := fun f => by
    rw [hR, Realization.rename_weight, Realization.weight, cen]
  have w0 : R.weight (.inl 0) = 4 * (2 * Complex.arg ⟨dT, nT⟩ / (4 * π)) := by rw [wR]; exact wT
  have w1 : R.weight (.inl 1) = 4 * (2 * Complex.arg ⟨dB, nB⟩ / (4 * π)) := by rw [wR]; exact wB
  have lat : ∀ c, R.weight (.inr c) = if ZMod.castHom (Dvd.intro 4 rfl) (ZMod 2) c = 0 then d else u := by
    intro c
    rw [wR]
    have : ∀ c : Fin 8, (D.real z0).solid 0 (eF (.inr c)) = if ZMod.castHom (Dvd.intro 4 rfl : 2 ∣ 2 * 4) (ZMod 2) c = 0 then d else u := by
      intro c
      fin_cases c
      · rw [if_pos (by decide)]; exact (tri ⟨2, by decide⟩ ⟨7, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide +kernel)).trans (sD (7, 0, 1) (by simp))
      · rw [if_neg (by decide)]; exact (tri ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide +kernel)).trans (sU (0, 1, 2) (by simp))
      · rw [if_pos (by decide)]; exact (tri ⟨4, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide +kernel)).trans (sD (1, 2, 3) (by simp))
      · rw [if_neg (by decide)]; exact (tri ⟨5, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide) (by decide +kernel)).trans (sU (2, 3, 4) (by simp))
      · rw [if_pos (by decide)]; exact (tri ⟨6, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨5, by decide⟩ (by decide) (by decide +kernel)).trans (sD (3, 4, 5) (by simp))
      · rw [if_neg (by decide)]; exact (tri ⟨7, by decide⟩ ⟨4, by decide⟩ ⟨5, by decide⟩ ⟨6, by decide⟩ (by decide) (by decide +kernel)).trans (sU (4, 5, 6) (by simp))
      · rw [if_pos (by decide)]; exact (tri ⟨8, by decide⟩ ⟨5, by decide⟩ ⟨6, by decide⟩ ⟨7, by decide⟩ (by decide) (by decide +kernel)).trans (sD (5, 6, 7) (by simp))
      · rw [if_neg (by decide)]; exact (tri ⟨9, by decide⟩ ⟨6, by decide⟩ ⟨7, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide +kernel)).trans (sU (6, 7, 0) (by simp))
    exact this c
  have lt1 : R.weight (.inl 0) < R.weight (.inl 1) := by
    rw [w0, w1]; have := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left c1 two_pos) (by positivity : 0 < 4 * π); linarith
  have lt2 : d < u := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left c2 two_pos) (by positivity)
  have lt3 : u - d < R.weight (.inl 1) - R.weight (.inl 0) := by
    have e1 : u - d = 2 * (Complex.arg ⟨dU, nU⟩ - Complex.arg ⟨dD, nD⟩) / (4 * π) := by rw [hu, hd]; ring
    have e2 : R.weight (.inl 1) - R.weight (.inl 0) = 4 * (2 * (Complex.arg ⟨dB, nB⟩ - Complex.arg ⟨dT, nT⟩) / (4 * π)) := by rw [w0, w1]; ring
    have := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left c3 two_pos) (by positivity : 0 < 4 * π)
    have p : 0 < 2 * (Complex.arg ⟨dB, nB⟩ - Complex.arg ⟨dT, nT⟩) / (4 * π) := by
      have : 0 < Complex.arg ⟨dB, nB⟩ - Complex.arg ⟨dT, nT⟩ := by linarith
      positivity
    rw [e1, e2]; linarith
  haveI : NeZero 4 := ⟨by norm_num⟩
  have gap : ∀ M S, IsGreatest {x | ∃ A, Intersecting (Antiprisms.inc 4) A ∧ x = wt R.weight A} M →
      IsGreatest {x | ∃ v, x = wt R.weight (Realize.star (Antiprisms.inc 4) v)} S → M - S = u - d ∧ 0 < M - S := by
    intro M S hM hS
    have := (Antiprisms.rotation_gap (n := 4) le_rfl R.weight_pos lat hM hS).1
      (mul_neg_of_neg_of_pos (by linarith) (by linarith))
    refine ⟨?_, this.2⟩
    rw [this.1, abs_of_neg (by linarith), abs_of_pos (by linarith), min_eq_right (by linarith)]
  refine ⟨R, u, d, fun v => pv v, ?_, lat, lt1, lt2, lt3, fun v hv => ?_, fun M S hM hS => ?_, ?_, ?_, ?_, ?_⟩
  · have : R.body = (D.real z0).body := by
      change convexHull ℝ (range fun v => D.p (eV v)) = convexHull ℝ (range D.p)
      rw [show range (fun v => D.p (eV v)) = range D.p from eV.surjective.range_comp D.p]
    rw [Realization.centroid, this]; exact cen
  · have m1 : IsGreatest {x | ∃ A, Intersecting (Antiprisms.inc 4) A ∧ x = wt R.weight A} (wt R.weight (Realize.star (Antiprisms.inc 4) v)) :=
      ⟨⟨_, hv.1, rfl⟩, by rintro _ ⟨A, hA, rfl⟩; exact hv.2 A hA⟩
    have m2 : IsGreatest {x | ∃ v, x = wt R.weight (Realize.star (Antiprisms.inc 4) v)} (wt R.weight (Realize.star (Antiprisms.inc 4) v)) :=
      ⟨⟨v, rfl⟩, by rintro _ ⟨w, rfl⟩; exact hv.2 _ (star_intersecting w)⟩
    have := (gap _ _ m1 m2).2; linarith
  · obtain ⟨e1, -⟩ := gap M S hM hS
    have sv : ∀ v, wt R.weight (Realize.star (Antiprisms.inc 4) v) = R.weight (.inl 0) + (2 * u + d) ∨
        wt R.weight (Realize.star (Antiprisms.inc 4) v) = R.weight (.inl 1) + (u + 2 * d) := by
      intro v
      obtain ⟨n1, n2, n3⟩ := star4_ne v
      rw [star4 v, wt, Finset.sum_insert (by simp), Finset.sum_insert (by simp [n1, n2]), Finset.sum_insert (by simp [n3]), Finset.sum_singleton,
        lat, lat, lat]
      rcases star4_par v with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩
      · left; rw [b1, if_neg b2, if_neg b3, if_pos rfl]; ring
      · right; rw [b1, if_pos b2, if_pos b3, if_neg (by decide)]; ring
    have one : R.weight (.inl 1) + (u + 2 * d) ≤ S := by
      have k := hS.2 ⟨1, rfl⟩
      rcases sv 1 with h | h
      · have a := hS.1
        obtain ⟨v, hv⟩ := a
        rw [h] at k
        exfalso
        rw [star4_one, wt, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
          lat, lat, lat, if_pos (by decide +kernel), if_neg (by decide +kernel), if_pos (by decide +kernel)] at h
        linarith
      · rwa [h] at k
    have two : S ≤ R.weight (.inl 1) + (u + 2 * d) := by
      obtain ⟨v, hv⟩ := hS.1
      rcases sv v with h | h <;> rw [hv, h]
      linarith
    obtain ⟨-, ⟨x1, x2⟩, ⟨x3, x4⟩, x5, x6⟩ := decimals
    rw [← w1] at x1 x2; rw [← hu] at x3 x4; rw [← hd] at x5 x6
    refine ⟨e1, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith
  all_goals
    obtain ⟨⟨y1, y2⟩, ⟨x1, x2⟩, ⟨x3, x4⟩, x5, x6⟩ := decimals
    rw [← w0] at y1 y2; rw [← w1] at x1 x2; rw [← hu] at x3 x4; rw [← hd] at x5 x6
    rw [abs_le]; constructor <;> linarith
end Frustum
end Check
end Realize
