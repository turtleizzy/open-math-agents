import Dec30NXSolidLift

/-! When the level is a unit cube, an explicit section of the first norm suffices. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne

set_option maxHeartbeats 2000000

namespace Solid

theorem shuffle {R : Type*} [CommRing R] (a s X : R) :
    norm3 (a^3) (2+X) ((X-1)*s) ((X-1)*s^2) =
    norm3 1 (2+X) ((X-1)*(a*s)) ((X-1)*(a*s)^2) := by
  unfold norm3
  ring

variable {n m a p : ℤ} {k : ℕ}

theorem image_cube (e : a^3 ≡ n [ZMOD m]) (c : IsCoprime a m) (X : Eis) :
    Image m n X := by
  obtain ⟨s,f⟩ := inverse c
  have e1 : EqE m ((a:Eis)^3) n := by simpa using EqE.cast e
  have f1 : EqE m ((a:Eis)*s) 1 := by simpa using EqE.cast f
  let A := 2+X
  let B := (X-1)*(s:Eis)
  let C := (X-1)*(s:Eis)^2
  refine ⟨A,B,C,?_⟩
  have z : EqE m (norm3 ((a:Eis)^3) A B C) (norm3 (n:Eis) A B C) := by
    unfold norm3
    exact (((EqE.refl _ _).add (e1.mul_right _)).add ((e1.pow 2).mul_right _)).sub
      ((((e1.mul_left _).mul_right _).mul_right _).mul_right _)
  apply EqE.trans _ z
  dsimp only [A,B,C]
  rw [shuffle]
  have j := EqE.norm3' 1 (EqE.refl m (2+X)) (f1.mul_left (X-1)) ((f1.pow 2).mul_left (X-1))
  rw [show norm3 (1:Eis) (2+X) ((X-1)*1) ((X-1)*1^2)=27*X by unfold norm3;ring] at j
  exact j.symm

theorem cop_root (e : a^3 ≡ n [ZMOD p^k]) (h : IsCoprime n p) :
    IsCoprime a (p^k) := by
  have i := cop_transfer e.symm (h.pow_right (n:=k))
  rw [show a^3=a*a^2 by ring] at i
  exact i.of_mul_left_left

theorem image_power (h : Toric.Local p n) (i : IsCoprime n p) (k : ℕ) (X : Eis) :
    Image (p^k) n X := by
  obtain ⟨a,e⟩ := at_root h k
  exact image_cube e (cop_root e i) X

#print axioms image_power

end Solid

end ThreeCubesResearch.NX
