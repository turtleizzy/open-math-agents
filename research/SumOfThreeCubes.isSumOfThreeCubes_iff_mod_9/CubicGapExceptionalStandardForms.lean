import CubicGapExceptionalEveryTargetCenter
import CubicGapExceptionalChartEliminant
import CubicGapExceptionalSplitLevel

/-! Actual integral nodal coordinate forms and their specialization in
any commutative ring, including real, p-adic and polynomial coefficients. -/
namespace ThreeCubesResearch.CubicGapExceptionalStandardForms
open CubicPath TangentPencil CubicGapExceptionalTangentChart CubicGapExceptionalChartForms
open CubicGapExceptionalCubicCriteria Polynomial

def a (n x z : ℤ) := surface n (U x z)
def b (n x y z : ℤ) := 3*mix n (U x z) (J x y z)
def c (n x y z : ℤ) := 3*mix n (J x y z) (U x z)
def d (n x y z : ℤ) := surface n (J x y z)

def R₁ (x z : ℤ) := scale (-3*q₁ x z) (U x z)
def R₂ (x y z : ℤ) := scale (-3*q₁ x z) (J x y z)

def F (n x y z e : ℤ) :=
  forms (a n x z) (b n x y z) (c n x y z) (d n x y z) (twist x y z) (O x y z e) (R₁ x z) (R₂ x y z)

theorem map_O {K : Type*} [CommRing K] (x y z e : ℤ) (i : Fin 4) :
    ((O x y z e i:ℤ):K)=O (x:K) y z e i := by fin_cases i <;> rfl

theorem map_U {K : Type*} [CommRing K] (x z : ℤ) (i : Fin 4) :
    ((U x z i:ℤ):K)=U (x:K) z i := by fin_cases i <;> simp [U]
theorem map_V {K : Type*} [CommRing K] (y z : ℤ) (i : Fin 4) :
    ((V y z i:ℤ):K)=V (y:K) z i := by fin_cases i <;> simp [V]
theorem map_q₁ {K : Type*} [CommRing K] (x z : ℤ) : ((q₁ x z:ℤ):K)=q₁ (x:K) z := by simp [q₁]
theorem map_J {K : Type*} [CommRing K] (x y z : ℤ) (i : Fin 4) :
    ((J x y z i:ℤ):K)=J (x:K) y z i := by simp [J,lin,cross,map_U,map_V,map_q₁]
theorem map_twist {K : Type*} [CommRing K] (x y z : ℤ) :
    ((twist x y z:ℤ):K)=twist (x:K) y z := by simp [twist,cross,map_q₁,q₂]

theorem specialization {K : Type*} [CommRing K] (n x y z e : ℤ) (s t : K) :
    CubicGapCrossedGeometry.chart (F n x y z e) s t=chart (n:K) x y z e s t := by
  rw [F,atPoint]; funext i
  dsimp only [a,b,c,d,chart,CubicGapExceptionalNodalChord.point,R₁,R₂,scale,surface,mix]
  simp [map_O,map_U,map_J,map_twist,map_q₁]

theorem nonzero_rows {x y z : ℤ} (xn : x≠0) (zn : z≠0) (xz : x^2≠z^2) :
    ∀ i : Fin 3, R₁ x z i.castSucc≠0 ∨ R₂ x y z i.castSucc≠0 := by
  have qn := (CubicGapExceptionalTangentIrreducible.nonsingular xn zn xz).1
  intro i; fin_cases i <;> simp [R₁,R₂,scale,U,J,V,lin,qn,zn,xn]

theorem linear_nonzero {n x y z e : ℤ} (nz : n≠0) (en : e≠0) (xn : x≠0) (yn : y≠0) (zn : z≠0)
    (xz : x^2≠z^2) (on : x^3+y^3+z^3=n*e^3) :
    L (a n x z) (b n x y z) (c n x y z) (d n x y z) (twist x y z)≠0 := by
  have az : a n x z≠0 := by rw [a,leading]; exact (CubicGapExceptionalTangentIrreducible.nonsingular xn zn xz).2
  have kn : twist x y z≠0 := by rw [discriminant,on]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr xn) yn) (pow_ne_zero _ zn)) (mul_ne_zero nz (pow_ne_zero _ en))
  have cz : c n x y z=0 := CubicGapExceptionalSplitLevel.coefficient_zero ..
  intro zero
  have canon : L (a n x z) (b n x y z) (c n x y z) (d n x y z) (twist x y z)=
      C (3*(a n x z:ℚ)*twist x y z-c n x y z)*X+C ((b n x y z:ℚ)*twist x y z-3*d n x y z) := by
    dsimp [L,CubicGapExceptionalContraction.slope]; simp [map_mul,map_sub,map_ofNat,C_eq_intCast]; ring
  have z₁ := congrArg (fun p : ℚ[X] => p.coeff 1) (zero.symm.trans canon)
  simp only [coeff_zero,coeff_add,coeff_C_mul,coeff_X,coeff_C] at z₁
  norm_num [cz,az,kn] at z₁

#print axioms specialization
#print axioms nonzero_rows
#print axioms linear_nonzero
end ThreeCubesResearch.CubicGapExceptionalStandardForms
