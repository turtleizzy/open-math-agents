import Dec28SkewInner

/-! Recover the denominator congruence from the norm equation and check the normalization factors. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer

variable {n k e C D Y d r : ℤ} {U : Vec ℤ} {T V : Eis}
open CRSplit

theorem Row.root_back (w : Row n C D r Y d T V U) (h : Data n C D U) : D∣C+3*r^2 := by
  have v : D^3∣N n (G n C D r) := by
    rw [w.factor]
    exact dvd_mul_of_dvd_right (dvd_mul_right ..) _
  let x := W n C D+3*C^2*r^2
  have y : D^3∣x^3 := by
    have eq : x^3=N n (G n C D r)+D^3*
        (-n*C^6+n^2*D^3*C^3-3*n*x*C^3) := by
      unfold x
      simp only [N,G]
      ring
    rw [eq]
    exact dvd_add v (dvd_mul_right ..)
  have j := (Int.pow_dvd_pow_iff (by decide : 3≠0)).mp y
  apply (h.cop.pow_right (n:=2)).dvd_of_dvd_mul_left
  rw [show C^2*(C+3*r^2)=x+D*(n*D^2) by unfold x W;ring]
  exact dvd_add j (dvd_mul_right ..)

theorem Frame.units (f : Frame n k C D e) :
    IsCoprime n k ∧ IsCoprime n e ∧ IsCoprime (k^3-n) e := by
  have nk : IsCoprime n k := by
    obtain ⟨u,v,h⟩ := f.cop
    exact ⟨-u,v+u*k^2,by linear_combination h⟩
  have ne : IsCoprime n e := by
    have c := cop_mod (nk.pow_right (n:=4))
      (show k^4 ≡ e*C [ZMOD n] from Int.modEq_iff_dvd.mpr ⟨8*k,by linear_combination f.c⟩)
    exact c.of_mul_right_left
  have dc : IsCoprime (k^3-n) (9*k^4) :=
    (show IsCoprime (k^3-n) 9 by simpa using f.split.three.pow_right (n:=2)).mul_right
      f.cop.pow_right
  exact ⟨nk,ne,(cop_mod dc f.residue.symm).of_mul_right_left⟩

#print axioms Row.root_back
#print axioms Frame.units

end ThreeCubesResearch.CubicBalance
