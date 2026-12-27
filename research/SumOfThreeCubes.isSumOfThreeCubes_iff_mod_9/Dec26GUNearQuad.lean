import Dec26GUOppMove
import CubicGapPell
import Mathlib.Data.Int.LeastGreatest

/-! A change of sign of a cubic in the values of two quadratics. -/
namespace ThreeCubesResearch.GUNear

structure Quad where
  a : ℤ
  b : ℤ
  c : ℤ
  ha : 0<a
  hb : 0≤b
  hc : 0≤c

namespace Quad

def val (f : Quad) (t : ℤ) := f.a*t^2+f.b*t+f.c

def width (f : Quad) := f.a+f.b+f.c

def err (f : Quad) := 144*f.width^3

variable (f : Quad) {t : ℤ}

theorem pos : 0<f.width := by unfold width; linarith [f.ha,f.hb,f.hc]
theorem err_pos : 0<f.err := by have := f.pos; unfold err; positivity

theorem lower (ht : 1≤t) : t^2≤f.val t := by
  have a : 1≤f.a := f.ha
  unfold val
  nlinarith [f.hb,f.hc,sq_nonneg t]

theorem upper (ht : 1≤t) : f.val t≤f.width*t^2 := by
  have x : t≤t^2 := by nlinarith
  unfold val width
  nlinarith [f.hb,f.hc]

theorem mono (ht : 1≤t) : f.val t≤f.val (t+1) := by
  unfold val
  nlinarith [f.ha,f.hb]

theorem next (ht : 1≤t) : f.val (t+1)≤4*f.val t := by
  have x : (t+1)^2≤4*t^2 := by nlinarith
  unfold val
  nlinarith [f.ha,f.hb,f.hc]

theorem diff (ht : 1≤t) : f.val (t+1)-f.val t≤3*f.width*t := by
  unfold val width
  nlinarith [f.ha,f.hb,f.hc]

theorem jump (ht : 1≤t) : f.val (t+1)^3-f.val t^3≤f.err*t^5 := by
  let X := f.val (t+1)
  let Y := f.val t
  let Z := 4*f.width*t^2
  have h₀ : 0≤Y := (sq_nonneg _).trans (f.lower ht)
  have h₁ : Y≤X := f.mono ht
  have h₂ : X≤Z := (f.next ht).trans (mul_le_mul_of_nonneg_left (f.upper ht)
    (show (0:ℤ)≤4 by decide) |>.trans_eq (by unfold Z; ring))
  have hs : (X^2+X*Y+Y^2)≤3*Z^2 := by
    nlinarith [sq_nonneg (X-Y)]
  have h := mul_le_mul (f.diff ht) hs
    (show 0≤X^2+X*Y+Y^2 by nlinarith [sq_nonneg (X+Y)]) (show 0≤3*f.width*t by
      have := f.pos
      have tt : 0<t := by omega
      positivity)
  unfold X Y Z at h
  unfold err
  linear_combination h

end Quad

variable {f g : Quad} {C K t : ℤ}

theorem high (f g : Quad) (hc : 0<C) (K : ℤ) :
    ∃ t : ℤ, K≤t ∧ C*g.val t<4*f.val t^3 := by
  let t := max (C*g.width+1) K
  have hg := g.pos
  have z : C*g.width<t := by unfold t;omega
  have ht : 1≤t := by nlinarith
  refine ⟨t,le_max_right _ _,?_⟩
  have lo := pow_le_pow_left₀ (sq_nonneg _) (f.lower ht) 3
  have up := mul_le_mul_of_nonneg_left (g.upper ht) hc.le
  have lt : C*g.width<4*t^4 := by nlinarith [show 1≤t^2 by nlinarith]
  have tt := mul_lt_mul_of_pos_right lt (sq_pos_of_ne_zero (show t≠0 by omega))
  linarith

theorem cross (hc : 0<C) (hk : 1≤K) {i : ℤ}
    (h0 : 4*f.val K^3-C*g.val K< i) :
    ∃ t : ℤ, K≤t ∧ 4*f.val t^3-C*g.val t< i ∧ i≤4*f.val (t+1)^3-C*g.val (t+1) := by
  let P : ℤ → Prop := fun z => K≤z ∧ i≤4*f.val z^3-C*g.val z
  obtain ⟨k,hk',he⟩ := high f g (show 0<C+|i| by positivity) K
  have ht : 1≤k := hk.trans hk'
  have hp : P k := by
    have hg : 1≤g.val k := le_trans (by nlinarith : 1≤k^2) (g.lower ht)
    exact ⟨hk',by nlinarith [abs_nonneg i,le_abs_self i]⟩
  obtain ⟨j,⟨hj,e⟩,least⟩ :=
    Int.exists_least_of_bdd (P:=P) ⟨K,fun _ z => z.1⟩ ⟨k,hp⟩
  have hne : j≠K := by intro h;rw [h] at e;omega
  have l : K≤j-1 := by omega
  refine ⟨j-1,l,?_,by simpa using e⟩
  by_contra! a
  have := least (j-1) ⟨l,a⟩
  omega

#print axioms Quad.jump
#print axioms cross
end ThreeCubesResearch.GUNear
