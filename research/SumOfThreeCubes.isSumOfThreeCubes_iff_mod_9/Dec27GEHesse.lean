import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Split cubic companions, with a denominator test in Hesse coordinates. -/
namespace ThreeCubesResearch.Dec27GE.Hesse

def num (q v : ℚ) := q^3+3*q^2*v-9*q*v^2-3*v^3

theorem split_formula (q v : ℚ) (h : q^2+3*v^2 ≠ 0) :
    (num q v/(2*(q^2+3*v^2)))^3 + (num q (-v)/(2*(q^2+3*v^2)))^3 =
      (q^3-9*q*v^2)/4 := by
  unfold num
  field_simp
  ring

theorem split_input (z q v n : ℤ)
    (h : 4*n=4*z^3+q^3-9*q*v^2) :
    ∃ x y : ℚ, x^3+y^3+(z:ℚ)^3=n := by
  have hr : 4*(n:ℚ)=4*(z:ℚ)^3+(q:ℚ)^3-9*(q:ℚ)*(v:ℚ)^2 := by exact_mod_cast h
  by_cases he : (q:ℚ)^2+3*(v:ℚ)^2 = 0
  · have hq : (q:ℚ)=0 := by nlinarith [sq_nonneg (v:ℚ)]
    rw [hq] at hr
    exact ⟨0,0,by linarith⟩
  refine ⟨_,_,(congrArg (fun t => t+(z:ℚ)^3) (split_formula q v he)).trans ?_⟩
  linarith

def H (X Y Z : ℤ) := X^3+Y^3+Z^3+6*X*Y*Z

theorem split_equation (X Y Z : ℤ) :
    4*3*(X^3+Y^3+Z^3+6*X*Y*Z)=4*(X+Y+Z)^3+
      (3*Y-(X+Y+Z))^3-9*(3*Y-(X+Y+Z))*(X-Z)^2 := by ring

def K (r s : ℤ) := r^2-r*s+s^2
def U (r s : ℤ) := r^3-3*r^2*s+s^3

theorem norm (r s : ℤ) : K (U r s) (U s r) = (K r s)^3 := by
  unfold K U
  ring

theorem lift (r s d Z : ℤ) :
    (d*U r s)^3 + (d*U s r)^3 + (K r s*(3*Z+d*(r+s)))^3 =
      3*H (Z+d*r) (Z+d*s) Z * (K r s)^3 := by
  unfold H K U
  ring

theorem coprime (r s : ℤ) (hrs : IsCoprime r s) (hk : IsCoprime (K r s) 3) :
    IsCoprime (K r s) (U r s) := by
  have hr : IsCoprime (K r s) r := by
    rw [show K r s=s*s+r*(r-s) by unfold K; ring]
    exact (hrs.symm.mul_left hrs.symm).add_mul_left_left (r-s)
  have hs : IsCoprime (K r s) s := by
    rw [show K r s=r*r+s*(s-r) by unfold K; ring]
    exact (hrs.mul_left hrs).add_mul_left_left (s-r)
  have hu : IsCoprime (K r s) (3*(r*r)*s) :=
    (hk.mul_right (hr.mul_right hr)).mul_right hs
  rw [show U r s= -(3*(r*r)*s)+K r s*(r+s) by unfold U K; ring]
  exact (hu.neg_right.symm.add_mul_left_left (r+s)).symm

theorem denominator (r s d e : ℤ) (hrs : IsCoprime r s) (hk : IsCoprime (K r s) 3) :
    K r s ∣ e*d*U r s ↔ K r s ∣ e*d := by
  constructor
  · exact (coprime r s hrs hk).dvd_of_dvd_mul_right
  · exact fun h => dvd_mul_of_dvd_left h _

theorem solution (r s d Z : ℤ) (hn : K r s ≠ 0) (hd : K r s ∣ d) :
    ∃ x y z : ℤ, x^3+y^3+z^3 = 3*H (Z+d*r) (Z+d*s) Z := by
  obtain ⟨e,he⟩ := hd
  refine ⟨e*U r s,e*U s r,3*Z+d*(r+s),?_⟩
  apply mul_right_cancel₀ (pow_ne_zero 3 hn)
  rw [he]
  linear_combination lift r s (K r s*e) Z

end ThreeCubesResearch.Dec27GE.Hesse

#print axioms ThreeCubesResearch.Dec27GE.Hesse.split_formula
#print axioms ThreeCubesResearch.Dec27GE.Hesse.split_input
#print axioms ThreeCubesResearch.Dec27GE.Hesse.split_equation
#print axioms ThreeCubesResearch.Dec27GE.Hesse.norm
#print axioms ThreeCubesResearch.Dec27GE.Hesse.lift
#print axioms ThreeCubesResearch.Dec27GE.Hesse.coprime
#print axioms ThreeCubesResearch.Dec27GE.Hesse.denominator
#print axioms ThreeCubesResearch.Dec27GE.Hesse.solution
