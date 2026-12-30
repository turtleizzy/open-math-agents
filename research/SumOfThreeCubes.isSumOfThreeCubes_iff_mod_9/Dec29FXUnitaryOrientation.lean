import Dec29FXUnitaryEis

/-! Even congruence at nine forces one of two determinants. -/

namespace ThreeCubesResearch.FX.Unitary

open Matrix EisensteinResidual QuadraticAlgebra

theorem cubes (x : ℤ) :
    x^3%9 = if x%3=0 then 0 else if x%3=1 then 1 else 8 := by
  have t : x^3 ≡ (x%3)^3 [ZMOD 9] := by
    let a := x%3
    let b := x/3
    have l : x=a+3*b := by unfold a b; omega
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-a^2*b-3*a*b^2-3*b^3, by
      change a^3-x^3=9*(-a^2*b-3*a*b^2-3*b^3)
      rw [l]
      ring⟩
  rw [show x^3%9=(x%3)^3%9 from t]
  rcases (show x%3=0 ∨ x%3=1 ∨ x%3=2 by omega) with u|u|u <;> rw [u] <;> decide

theorem cube_sign {x y z n : ℤ} (hn : n%9=3 ∨ n%9=6)
    (eq : n≡x^3+y^3+z^3 [ZMOD 9]) :
    x%3=y%3 ∧ x%3=z%3 ∧ (x%3=1 ∨ x%3=2) ∧ n%3=0 := by
  unfold Int.ModEq at eq
  rw [Int.add_emod,Int.add_emod (x^3),cubes,cubes,cubes] at eq
  split_ifs at eq <;> omega

theorem scalar_cube (t : E 3) : (t^3).im=0 := by
  have z : (3:ZMod 3)=0 := by decide
  rw [show t^3=t*t*t by ring]
  simp only [im_mul,re_mul]
  linear_combination (t.re^2*t.im-t.re*t.im^2)*z

theorem reduced {A : Mat (E 3)} {x y z : ℤ}
    (a : (y:ZMod 3)=x) (b : (z:ZMod 3)=x) (c : (x:ZMod 3)^2=1)
    (h : A*X 0=(red 3).mapMatrix (target x y z)*A) :
    A.det.re=0 := by
  let w := red 3 W
  let Z := red 3 (star W)
  let r := (x:E 3)
  have s : w+Z+1=0 := by
    simpa only [map_add,map_one,map_zero] using congrArg (red 3) Wtrace
  have p : w*Z=1 := by
    simpa only [map_mul,map_one] using congrArg (red 3) Wnorm
  have d : r^2=1 := by
    rw [sq]
    rw [sq] at c
    apply QuadraticAlgebra.ext <;> simp [r,c]
  have k : red 3 (beta y z)= -r*Z := by
    rw [show -r*Z=r+r*w by linear_combination -r*s]
    apply QuadraticAlgebra.ext <;> simp [w,r,red,beta,W,a,b]
  have l : red 3 (star (beta y z))= -r*w := by
    rw [show -r*w=r+r*Z by linear_combination -r*s]
    apply QuadraticAlgebra.ext <;> simp [Z,r,red,beta,W,star_mk,a,b]
  have f : red 3 ((y:Eis)+z)=2*r := by
    apply QuadraticAlgebra.ext <;> simp [r,red,a,b,two_mul]
  have g : (red 3).mapMatrix (target x y z)=M w Z r (-r*Z) (-r*w) (2*r) := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [RingHom.mapMatrix_apply,target,M,k,l,←f,w,Z,r]
  have q : (-r*Z)*(-r*w)=1 := by
    linear_combination (w*Z)*d+p
  have c3 : (3:E 3)=0 := by
    apply QuadraticAlgebra.ext
    · simpa using (show (3:ZMod 3)=0 by decide)
    · simp
  have e : r^3+2*r*(-r*Z)*(-r*w)=0 := by
    linear_combination r*d+2*r*q+r*c3
  rw [g] at h
  obtain ⟨t,u⟩ := residual_class s p q e h
  rw [u,re_mul,scalar_cube]
  simp [r,w,red,W]

theorem orientation {A T : Mat Eis} {x y z n : ℤ} (hn : n%9=3 ∨ n%9=6)
    (ha : Aᴴ*J*A=J)
    (h : A*X (n:Eis)=target x y z*A+(9 : Eis) • T) :
    A.det=W ∨ A.det= -W := by
  obtain ⟨a,b,c,d⟩ := cube_sign hn (det_mod9 ha h)
  have u : (y:ZMod 3)=x := (ZMod.intCast_eq_intCast_iff _ _ 3).mpr a.symm
  have v : (z:ZMod 3)=x := (ZMod.intCast_eq_intCast_iff _ _ 3).mpr b.symm
  have t : (x:ZMod 3)^2=1 := by
    rcases c with c|c
    · rw [show (x:ZMod 3)=((1:ℤ):ZMod 3) from
        (ZMod.intCast_eq_intCast_iff _ _ 3).mpr c]
      decide
    · rw [show (x:ZMod 3)=((2:ℤ):ZMod 3) from
        (ZMod.intCast_eq_intCast_iff _ _ 3).mpr c]
      decide
  have r : (n:ZMod 3)=0 := by
    simpa using (ZMod.intCast_eq_intCast_iff n 0 3).mpr d
  have e : (red 3).mapMatrix (X (n:Eis))=X 0 := by
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [X,RingHom.mapMatrix_apply,red,r]
  have z' := eq_red (m:=3) (by decide) h
  rw [e] at z'
  apply det_shape (det_unitary ha)
  rw [RingHom.map_det]
  exact reduced u v t z'

#print axioms cubes
#print axioms cube_sign
#print axioms scalar_cube
#print axioms reduced
#print axioms orientation

end ThreeCubesResearch.FX.Unitary
