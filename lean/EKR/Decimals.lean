/-
  The decimals of Example 3.6, and those for P(3,t,t) after Proposition 7.4.
-/
import EKR.Trig
import EKR.PrismWeights
set_option linter.all false
set_option linter.deprecated false

open Set
open scoped Real
namespace Realize.Trig

/-- **Example 3.6**: the prism over an equilateral triangle with all edges equal to 1 (circumradius 1/√3,
height 1). Its weights are ℓ = 0.269947 and b = 0.095080, the optimal families weigh 0.904920 and the stars
0.634973, each with an error of at most 0.0000005. -/
theorem example_3_6 {r : ℝ} (hr : 0 < r) (h3 : r ^ 2 = 1 / 3) (i : ZMod 3) (j : Fin 2) (v : Fin 2 × ZMod 3) :
    |(Prism.solid (n := 3) le_rfl hr one_pos).weight (.inr i) - 0.269947| ≤ 0.0000005 ∧
    |(Prism.solid (n := 3) le_rfl hr one_pos).weight (.inl j) - 0.095080| ≤ 0.0000005 ∧
    (∀ A, Optimal (Prism.inc 3) (Prism.solid (n := 3) le_rfl hr one_pos).weight A →
      |wt (Prism.solid (n := 3) le_rfl hr one_pos).weight A - 0.904920| ≤ 0.0000005) ∧
    |wt (Prism.solid (n := 3) le_rfl hr one_pos).weight (Realize.star (Prism.inc 3) v) - 0.634973| ≤ 0.0000005 := by
  have W := fun i => Prism.weights (n := 3) le_rfl hr one_pos rfl i j
  obtain ⟨o1, o2, o3⟩ := Prism.small hr one_pos
  have o3 := o3 v
  set R := Prism.solid (n := 3) le_rfl hr one_pos
  have s3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have p3 : 0 < √3 := by positivity
  have ell : ∀ i, R.weight (.inr i) = Real.arcsin (3/4) / π := by
    intro i
    rw [(W i).1]
    have c : Real.cos (π / (3:ℕ)) = 1/2 := by push_cast; exact Real.cos_pi_div_three
    have s : Real.sin (π / (3:ℕ)) = √3/2 := by push_cast; exact Real.sin_pi_div_three
    have q : √((1:ℝ)^2 + 4 * (r * (1/2))^2) = 2 / √3 := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
      have : 2 / √3 * (2 / √3) = 4/3 := by rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num
      rw [this]; linear_combination h3
    rw [c, s, q]; congr 2; rw [div_div_eq_mul_div]; linear_combination s3 / 4
  have a1 : ((84806207/100000000 : ℚ) : ℝ) < Real.arcsin (3/4) := by
    rw [Real.lt_arcsin_iff_sin_lt ⟨by have := Real.pi_pos; norm_num; linarith, by have := Real.pi_gt_three; norm_num; linarith⟩ ⟨by norm_num, by norm_num⟩]
    refine lt_of_le_of_lt (trig_ok (x := 84806207/100000000) (by decide +kernel)).2.2.2 ?_
    have : (trig (84806207/100000000)).su < 3/4 := by decide +kernel
    have := (Rat.cast_lt (K := ℝ)).2 this
    push_cast at this; exact this
  have a2 : Real.arcsin (3/4) < ((84806209/100000000 : ℚ) : ℝ) := by
    rw [Real.arcsin_lt_iff_lt_sin ⟨by norm_num, by norm_num⟩ ⟨by have := Real.pi_pos; norm_num; linarith, by have := Real.pi_gt_three; norm_num; linarith⟩]
    refine lt_of_lt_of_le ?_ (trig_ok (x := 84806209/100000000) (by decide +kernel)).2.2.1
    have : 3/4 < (trig (84806209/100000000)).sl := by decide +kernel
    have := (Rat.cast_lt (K := ℝ)).2 this
    push_cast at this; exact this
  obtain ⟨q1, q2⟩ := pi_bd
  norm_num [piL, piH] at a1 a2 q1 q2
  have pp := Real.pi_pos
  have l1 : 0.26994654 < Real.arcsin (3/4) / π := by rw [lt_div_iff₀ pp]; linarith
  have l2 : Real.arcsin (3/4) / π < 0.26994655 := by rw [div_lt_iff₀ pp]; linarith
  have e0 := ell 0
  have wb := (W i).2
  rw [ell i] at wb
  push_cast at wb
  refine ⟨?_, ?_, fun A hA => ?_, ?_⟩
  · rw [ell, abs_le]; constructor <;> linarith
  · rw [wb, abs_le]; constructor <;> linarith
  · obtain ⟨k, rfl⟩ := (o1 A).1 hA
    rw [o2 k, e0, abs_le]; constructor <;> linarith
  · rw [o3, e0, abs_le]; constructor <;> linarith

/-! ### The octahedra P(3,t,t) for t = 1.5 and t = 2.5 -/

def octOk (x : Switch.Box) (F : Switch.FaceData) (a b : ℚ) : Bool :=
  argOk ((Switch.Iv.quad F.n x.L x.U).l/64) ((Switch.Iv.quad F.n x.L x.U).u/64) ((x.D F).l/64) ((x.D F).u/64) a b

theorem oct {x : Switch.Box} {t : ℝ} (hx : x.ok = true) (h1 : (x.L:ℝ) ≤ t) (h2 : t ≤ x.U) {F : Switch.FaceData} {a b : ℚ}
    (h : octOk x F a b = true) {f : Fin 3 → Bool} (d : Solids.N ![3, t, t] f = Switch.quad F.n t / 64 ∧ Solids.D ![3, t, t] f = Switch.DD F t / 64) :
    ((a / (2 * piH) : ℚ) : ℝ) ≤ Solids.weight ![3, t, t] f ∧ Solids.weight ![3, t, t] f ≤ ((b / (2 * piL) : ℚ) : ℝ) := by
  have r : ∀ k, Switch.Ok x.L x.U (Switch.S k) (x.root k) := by
    simp only [Switch.Box.ok, Bool.and_eq_true] at hx
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hx
    intro k; fin_cases k
    · exact Switch.Ok.root h0
    · exact Switch.Ok.root h1
    · exact Switch.Ok.root h2
    · exact Switch.Ok.root h3
  have D : Switch.Ok x.L x.U (Switch.DD F) (x.D F) :=
    (((((r _).mul (r _)).mul (r _)).add ((Switch.Ok.quad _).mul (r _))).add ((Switch.Ok.quad _).mul (r _))).add ((Switch.Ok.quad _).mul (r _))
  have N := (Switch.Ok.quad (L := x.L) (U := x.U) F.n).1 t ⟨h1, h2⟩
  have D := D.1 t ⟨h1, h2⟩
  rw [Solids.weight, d.1, d.2]
  exact weight_bd h (by push_cast; linarith [N.1]) (by push_cast; linarith [N.2]) (by push_cast; linarith [D.1]) (by push_cast; linarith [D.2])

def b32 : Switch.Box := ⟨3/2, 3/2, ![250624220697/25000000000, 604152298679/100000000000, 587367006223/100000000000, 49497474683/10000000000], ![1002496882789/100000000000, 15103807467/2500000000, 36710437889/6250000000, 494974746831/100000000000]⟩
def b52 : Switch.Box := ⟨5/2, 5/2, ![1022252415013/100000000000, 636396103067/100000000000, 886002257333/100000000000, 604152298679/100000000000], ![511126207507/50000000000, 159099025767/25000000000, 443001128667/50000000000, 15103807467/2500000000]⟩

open Solids (octa H) in
/-- **After Proposition 7.4**, t = 1.5: the star at 3e₁ weighs 0.7272 and H weighs 0.6684, up to 0.00005. -/
theorem at_b32 (ha : ∀ i, 0 < (![3, 3/2, 3/2] : Fin 3 → ℝ) i) :
    |wt (Octa.P ha).weight (Realize.star octa (0, true)) - 0.7272| ≤ 1/20000 ∧ |wt (Octa.P ha).weight H - 0.6684| ≤ 1/20000 := by
  obtain ⟨d1, -, d3, -, d5, d6⟩ := Switch.data (3/2) (by norm_num)
  obtain ⟨l0, u0⟩ := oct (x := b32) (t := 3/2) (by decide +kernel) (by norm_num [b32]) (by norm_num [b32]) (F := Switch.ppp) (a := 134384161/100000000) (b := 134384163/100000000) (by decide +kernel) d1
  obtain ⟨l1, u1⟩ := oct (x := b32) (t := 3/2) (by decide +kernel) (by norm_num [b32]) (by norm_num [b32]) (F := Switch.ppm) (a := 115129162/100000000) (b := 115129164/100000000) (by decide +kernel) d3
  obtain ⟨l2, u2⟩ := oct (x := b32) (t := 3/2) (by decide +kernel) (by norm_num [b32]) (by norm_num [b32]) (F := Switch.pmm) (a := 92244279/100000000) (b := 92244281/100000000) (by decide +kernel) d5
  obtain ⟨l3, u3⟩ := oct (x := b32) (t := 3/2) (by decide +kernel) (by norm_num [b32]) (by norm_num [b32]) (F := Switch.mpp) (a := 55313206/100000000) (b := 55313208/100000000) (by decide +kernel) d6
  have sw := Switch.swap_weight (3/2) true true false
  have e1 : Realize.star octa (0, true) = {![true,true,true], ![true,true,false], ![true,false,true], ![true,false,false]} := by decide
  have e2 : H = {![true,true,true], ![true,true,false], ![true,false,true], ![false,true,true]} := by decide
  have s1 : ∀ w : (Fin 3 → Bool) → ℝ, wt w (Realize.star octa (0, true)) = w ![true,true,true] + (w ![true,true,false] + (w ![true,false,true] + w ![true,false,false])) := fun w => by
    rw [e1, wt, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have s2 : ∀ w : (Fin 3 → Bool) → ℝ, wt w H = w ![true,true,true] + (w ![true,true,false] + (w ![true,false,true] + w ![false,true,true])) := fun w => by
    rw [e2, wt, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [s1, s2, funext (Octa.weight_eq ha), ← sw]
  norm_num [piL, piH] at l0 l1 l2 l3 u0 u1 u2 u3
  rw [abs_le, abs_le]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

open Solids (octa H) in
/-- **After Proposition 7.4**, t = 2.5: the star at 3e₁ weighs 0.6739 and H weighs 0.7238, up to 0.00005. -/
theorem at_b52 (ha : ∀ i, 0 < (![3, 5/2, 5/2] : Fin 3 → ℝ) i) :
    |wt (Octa.P ha).weight (Realize.star octa (0, true)) - 0.6739| ≤ 1/20000 ∧ |wt (Octa.P ha).weight H - 0.7238| ≤ 1/20000 := by
  obtain ⟨d1, -, d3, -, d5, d6⟩ := Switch.data (5/2) (by norm_num)
  obtain ⟨l0, u0⟩ := oct (x := b52) (t := 5/2) (by decide +kernel) (by norm_num [b52]) (by norm_num [b52]) (F := Switch.ppp) (a := 150491912/100000000) (b := 150491914/100000000) (by decide +kernel) d1
  obtain ⟨l1, u1⟩ := oct (x := b52) (t := 5/2) (by decide +kernel) (by norm_num [b52]) (by norm_num [b52]) (F := Switch.ppm) (a := 107669444/100000000) (b := 107669446/100000000) (by decide +kernel) d3
  obtain ⟨l2, u2⟩ := oct (x := b52) (t := 5/2) (by decide +kernel) (by norm_num [b52]) (by norm_num [b52]) (F := Switch.pmm) (a := 57617730/100000000) (b := 57617732/100000000) (by decide +kernel) d5
  obtain ⟨l3, u3⟩ := oct (x := b52) (t := 5/2) (by decide +kernel) (by norm_num [b52]) (by norm_num [b52]) (F := Switch.mpp) (a := 88932634/100000000) (b := 88932636/100000000) (by decide +kernel) d6
  have sw := Switch.swap_weight (5/2) true true false
  have e1 : Realize.star octa (0, true) = {![true,true,true], ![true,true,false], ![true,false,true], ![true,false,false]} := by decide
  have e2 : H = {![true,true,true], ![true,true,false], ![true,false,true], ![false,true,true]} := by decide
  have s1 : ∀ w : (Fin 3 → Bool) → ℝ, wt w (Realize.star octa (0, true)) = w ![true,true,true] + (w ![true,true,false] + (w ![true,false,true] + w ![true,false,false])) := fun w => by
    rw [e1, wt, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have s2 : ∀ w : (Fin 3 → Bool) → ℝ, wt w H = w ![true,true,true] + (w ![true,true,false] + (w ![true,false,true] + w ![false,true,true])) := fun w => by
    rw [e2, wt, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [s1, s2, funext (Octa.weight_eq ha), ← sw]
  norm_num [piL, piH] at l0 l1 l2 l3 u0 u1 u2 u3
  rw [abs_le, abs_le]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

end Realize.Trig
