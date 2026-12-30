import Dec30NXSolidPower

/-! The two projections modulo prime powers where omega splits. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne

set_option maxHeartbeats 2000000

namespace Solid

def comp (a : ℤ) (X : Eis) := X.re+a*X.im

variable {a m : ℤ}

structure Omega (m : ℤ) (a : ℤ) : Prop where
  root : m∣a^2+a+1
  good : IsCoprime (2*a+1) m

variable (X Y : Eis)

theorem comp_cast (a x : ℤ) : comp a x=x := by simp [comp]

theorem comp_add (a : ℤ) : comp a (X+Y)=comp a X+comp a Y := by simp [comp];ring
theorem comp_sub (a : ℤ) : comp a (X-Y)=comp a X-comp a Y := by simp [comp];ring

theorem Omega.mul (i : Omega m a) :
    comp a (X*Y) ≡ comp a X*comp a Y [ZMOD m] := by
  obtain ⟨s,e⟩ := i.root
  refine Int.modEq_iff_dvd.mpr ⟨s*X.im*Y.im,?_⟩
  simp [comp]
  linear_combination X.im*Y.im*e

theorem Omega.conj (i : Omega m a) : Omega m (-1-a) := by
  constructor
  · rw [show (-1-a)^2+(-1-a)+1=a^2+a+1 by ring]
    exact i.root
  rw [show 2*(-1-a)+1= -(2*a+1) by ring]
  exact i.good.neg_left

theorem Omega.norm (i : Omega m a) :
    comp a X*comp (-1-a) X ≡ X.norm [ZMOD m] := by
  obtain ⟨s,e⟩ := i.root
  refine Int.modEq_iff_dvd.mpr ⟨s*X.im^2,?_⟩
  rw [norm_formula]
  unfold comp
  linear_combination X.im^2*e

theorem Omega.pow (i : Omega m a) (k : ℕ) :
    comp a (X^k) ≡ (comp a X)^k [ZMOD m] := by
  induction k with
  | zero => simp [comp,Int.ModEq]
  | succ k ih =>
    rw [pow_succ,pow_succ]
    exact (i.mul (X^k) X).trans (ih.mul_right _)

theorem Omega.triple (i : Omega m a) (n : ℤ) (Z : Eis) :
    comp a (norm3 (n:Eis) X Y Z) ≡
      norm3 n (comp a X) (comp a Y) (comp a Z) [ZMOD m] := by
  have step {U V : Eis} {x y : ℤ} (h : comp a U ≡ x [ZMOD m])
      (g : comp a V ≡ y [ZMOD m]) :
      comp a (U*V) ≡ x*y [ZMOD m] := (i.mul _ _).trans (h.mul g)
  have g (v : ℤ) : comp a v ≡ v [ZMOD m] := by rw [comp_cast]
  unfold norm3
  rw [comp_sub,comp_add,comp_add]
  have t : comp a (3:Eis) ≡ 3 [ZMOD m] := by simpa using g 3
  exact (((i.pow X 3).add (step (g n) (i.pow Y 3))).add
    (step (by simpa only [comp_cast] using i.pow n 2) (i.pow Z 3))).sub
      (step (step (step (step t (g n)) (Int.ModEq.refl _)) (Int.ModEq.refl _)) (Int.ModEq.refl _))

#print axioms Omega.norm
#print axioms Omega.triple

end Solid

end ThreeCubesResearch.NX
