import Dec30NXSolidRamified

/-! The Eisenstein correction for levels congruent to six modulo nine. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne

set_option maxHeartbeats 2000000

namespace Solid

def J : Eis := ⟨1,2⟩

def unitJ (d : ℤ) : Eis := 1+J*(d:Eis)^2

theorem normJ (d c : Eis) :
    norm3 (3*d) (3*c-J*c*(3*d)) (3*c) (-J*c) =
      27*(c^3*(1+3*d)*(1+J*d^2)) := by
  have j : J^2= -3 := by decide +kernel
  unfold norm3
  linear_combination -9*c^3*(1+3*d)*J*d^2*j

variable {m n d s x y : ℤ}

theorem cast_re (m : ℤ) (X : Eis) : ((m:Eis)*X).re=m*X.re := by simp
theorem cast_im (m : ℤ) (X : Eis) : ((m:Eis)*X).im=m*X.im := by simp

theorem scalar (i : x*y ≡ s [ZMOD m]) (X : Eis) : EqE m ((x:Eis)*(y:Eis)*X) ((s:Eis)*X) :=
  (by rw [←Int.cast_mul];exact (EqE.cast i).mul_right _)

theorem scalar_cancel {X Y : Eis} (i : IsCoprime x m)
    (h : EqE m ((x:Eis)*X) ((x:Eis)*Y)) : EqE m X Y :=
  ⟨cancel i (by simpa using h.re),cancel i (by simpa using h.im)⟩

theorem values (d : ℤ) : (unitJ d).re=1+d^2 ∧ (unitJ d).im=2*d^2 := by
  simp [unitJ,J,pow_two]

theorem coord (g : 2*x ≡ 1-3*s [ZMOD m])
    (t : (3+9*d^2)*s ≡ d^2-1 [ZMOD m]) :
    EqE m ((4:ℤ)*line x) (((1-9*s:ℤ):Eis)*unitJ d) := by
  obtain ⟨r,e⟩ := g.dvd
  obtain ⟨l,j⟩ := t.dvd
  obtain ⟨a,b⟩ := values d
  constructor
  · rw [cast_re,cast_re,a]
    dsimp only [line]
    exact Int.modEq_iff_dvd.mpr ⟨2*r+l,by linear_combination 2*e+j⟩
  rw [cast_im,cast_im,b]
  dsimp only [line]
  exact Int.modEq_iff_dvd.mpr ⟨-2*r+2*l,by linear_combination -2*e+2*j⟩

theorem wild_image {k : ℕ} (h : (3*d)%9=6)
    (g : 2*x ≡ 1-3*s [ZMOD 3^k]) (t : (3+9*d^2)*s ≡ d^2-1 [ZMOD 3^k]) :
    Image (3^k) (3*d) (line x) := by
  obtain ⟨c,w⟩ := unit_scale h s k
  have u := (scalar w (unitJ d)).trans (coord g t).symm
  rw [mul_assoc] at u
  have t4 : IsCoprime (4:ℤ) 3 := ⟨1,-1,by decide⟩
  have a := scalar_cancel (t4.pow_right (n:=k)) u
  push_cast at a
  refine ⟨3*c-J*c*(3*d),3*c,-J*c,?_⟩
  push_cast
  rw [normJ]
  exact a.symm.mul_left _

#print axioms normJ
#print axioms wild_image

end Solid

end ThreeCubesResearch.NX
