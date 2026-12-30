import Dec30QCCoxScale

/-! The homogeneous outputs of the quadric system are integral as soon as the cubic coefficient is nonzero. -/
namespace ThreeCubesResearch.QC

namespace Cox

open NormGrid EisensteinResidual QuadraticAlgebra FX.Unitary

variable {n a d x y z : ℤ} {q : Eis} {j : Block}

structure Decoded (n a : ℤ) (q : Eis) (j : Block) (x y z d : ℤ) : Prop where
  first : mul n j.A (R n j.B)=sc a (lineVec x d)
  second : mul n j.D (R n j.E)=sc q.norm (lineVec y d)
  p : N n j.A=a^2*(y+z)
  r : N n j.D=q.norm^2*(x+z)
  col : N (n:Eis) j.E=q*beta x z

theorem Decoded.mark_eq (h : Decoded n a q j x y z d) : mark n j=a*d := by
  rw [mark,h.first]
  rfl

theorem Decoded.cube_eq (h : Decoded n a q j x y z d) (hq : q.norm ≠ 0) :
    x^3+y^3+z^3=n*d^3 := by
  have e := congrArg (N n) h.second
  rw [norm_mul,h.r,norm_R,h.col,map_mul,norm_sc] at e
  apply cube
  apply mul_left_cancel₀ (pow_ne_zero 3 hq)
  linear_combination -e

theorem Scaled.decode (ha : a ≠ 0) (hq : q.norm ≠ 0)
    (h : Scaled n a q j (a^2*q.norm^2*x) (a^2*q.norm^2*y)
      (a^2*q.norm^2*z) (a^2*q.norm^2*d)) : Decoded n a q j x y z d := by
  have line (u : ℤ) : lineVec (a^2*q.norm^2*u) (a^2*q.norm^2*d)=
      sc (a^2*q.norm^2) (lineVec u d) := by simp [lineVec,sc]
  constructor
  · apply sc_inj (mul_ne_zero (pow_ne_zero 2 hq) ha)
    rw [h.first,line,sc_sc,show q.norm^2*a*a=a^2*q.norm^2 by ring]
  · apply sc_inj (mul_ne_zero (pow_ne_zero 2 ha) hq)
    rw [h.second,line,sc_sc,show a^2*q.norm*q.norm=a^2*q.norm^2 by ring]
  · apply mul_left_cancel₀ (pow_ne_zero 2 hq)
    linear_combination h.p
  · apply mul_left_cancel₀ (pow_ne_zero 2 ha)
    linear_combination h.r
  · have a₀ : (a:Eis) ≠ 0 := Int.cast_ne_zero.mpr ha
    have b₀ : (q.norm:Eis) ≠ 0 := Int.cast_ne_zero.mpr hq
    have q₀ : star q ≠ 0 := right_ne_zero_of_mul (by rw [←NormGrid.norm_eis]; exact b₀)
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 a₀) b₀) q₀)
    rw [h.gamma,beta_eq,beta_eq]
    simp only [Int.cast_mul,Int.cast_pow,NormGrid.norm_eis]
    ring

theorem decode (hn : ¬∃ i : ℤ, i^3=n) (ha : a ≠ 0) (hq : q.norm ≠ 0)
    (hg : IsCoprime (6*a) q.norm) (h : Quad n a q j) (hw : mark n j ≠ 0) :
    ∃ x y z d, Decoded n a q j x y z d ∧ mark n j=a*d ∧ x^3+y^3+z^3=n*d^3 := by
  obtain ⟨X,Y,Z,c⟩ := scaled h
  have hd := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hq) ha) hw
  obtain ⟨⟨x,e⟩,⟨y,f⟩,⟨z,g⟩,⟨d,u⟩⟩ := c.cleared hn hd hg
  rw [e,f,g,u] at c
  have v := c.decode ha hq
  exact ⟨x,y,z,d,v,v.mark_eq,v.cube_eq hq⟩

#print axioms Decoded.cube_eq
#print axioms Scaled.decode
#print axioms decode

end Cox

end ThreeCubesResearch.QC
