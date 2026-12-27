import Dec27TransferBasic
import Dec27CRSplitPrime

/-! An explicit resultant restricting the inert prime divisors. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

def bad (b : ℤ) (B : Eis) (y : ℤ) : ℤ :=
  (y^3+b*B.re^3)*(y^3-b*B.im^3)*(y^3-b*(B.re-B.im)^3)

def uConst (b : ℤ) (B : Eis) (y : ℤ) : ℤ :=
  y^3-b*(B.re^3+B.im^3-3*B.re*B.im^2)
def vConst (b : ℤ) (B : Eis) : ℤ := b*(3*B.re*B.im*(B.re-B.im))

theorem real_D (x y b : ℤ) (B : Eis) :
    (D b ⟨x,y⟩ B).re=x^3-3*y^2*x+uConst b B y := by
  simp [D,pow_succ,uConst]
  ring

theorem imag_D (x y b : ℤ) (B : Eis) :
    (D b ⟨x,y⟩ B).im=3*y*x^2-3*y^2*x-vConst b B := by
  simp [D,pow_succ,vConst]
  ring

def res (y U V : ℤ) :=
  27*U^2*y^3 + 27*U*V*y^3 - 54*U*y^6 - V^3 + 18*V^2*y^3 - 54*V*y^6

theorem bad_eq (b y : ℤ) (B : Eis) :
    res y (uConst b B y) (vConst b B)= -27*bad b B y := by
  unfold res uConst vConst bad
  ring

theorem res_dvd {p x y U V : ℤ}
    (h : p∣x^3-3*y^2*x+U) (j : p∣3*y*x^2-3*y^2*x-V) : p∣res y U V := by
  let a := -9*y^3*(-3*U-2*V+6*y^3)+x*9*y^2*(-V+6*y^3)
  let b := -9*U*y^3+V^2-18*V*y^3+54*y^6-3*x*y^2*(3*U+V)-3*x^2*y*(-V+6*y^3)
  rw [show res y U V=a*(x^3-3*y^2*x+U)+b*(3*y*x^2-3*y^2*x-V) by
    unfold a b res; ring]
  exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_right j _)

theorem bad_inert {p : ℕ} (hp : p.Prime) (gt : 3<p) (hi : p%3=2)
    {x y b : ℤ} {B : Eis} (d : (p:ℤ)∣(D b ⟨x,y⟩ B).norm) :
    (p:ℤ)∣ -27*bad b B y := by
  let C := D b ⟨x,y⟩ B
  have h : 3*(C.im:ZMod p)^2+((2:ZMod p)*C.re-C.im)^2=0 := by
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr d
    change (C.norm:ZMod p)=0 at e
    rw [norm_formula] at e
    push_cast at e
    linear_combination 4*e
  rw [add_comm] at h
  obtain ⟨a,i⟩ := CRSplit.inert_norm hp gt hi h
  have : Fact p.Prime := ⟨hp⟩
  have r : (C.re:ZMod p)=0 :=
    (mul_eq_zero.mp (by linear_combination a+i : 2*(C.re:ZMod p)=0)).resolve_left
      (CRSplit.prime_two_three hp gt).1
  have dr := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp r
  have di := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp i
  rw [←bad_eq]
  apply res_dvd (x:=x)
  · rw [←real_D];exact dr
  · rw [←imag_D];exact di

#print axioms bad_inert

end ThreeCubesResearch.ResidualTransfer
