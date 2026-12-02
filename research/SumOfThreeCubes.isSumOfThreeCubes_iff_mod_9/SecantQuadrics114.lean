module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Every nonsingular linear polar-ratio quadric at the chosen point for
114 has no rational projective line. Its polar form has signature (1,3).
Fixed rational ratios also bound every input denominator that can descend. -/

namespace ThreeCubesResearch.SecantQuadrics114

public abbrev Point := Fin 4 → ℚ

@[expose] public def center : Point := ![55956937,-14232281,-55648340,2]

public def bil (x y : Point) : ℚ :=
  55956937*x 0*y 0-14232281*x 1*y 1-55648340*x 2*y 2-228*x 3*y 3

public def quadric (L : Point →ₗ[ℚ] ℚ) (x : Point) :=
  bil x x-L x*bil center x

public def shear (L : Point →ₗ[ℚ] ℚ) : Point →ₗ[ℚ] Point :=
  LinearMap.id-(1/2:ℚ) • L.smulRight center

private theorem shear_apply (L : Point →ₗ[ℚ] ℚ) (x : Point) :
    shear L x=x-(L x/2) • center := by
  change x-((1/2:ℚ) • (L x • center))=_
  rw [smul_smul]; congr 2; ring

public theorem shear_form (L : Point →ₗ[ℚ] ℚ) (x : Point) :
    bil (shear L x) (shear L x)=quadric L x := by
  rw [shear_apply]
  simp only [quadric,bil,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  change 55956937*(x 0-L x/2*55956937)*(x 0-L x/2*55956937)-
    14232281*(x 1-L x/2*(-14232281))*(x 1-L x/2*(-14232281))-
    55648340*(x 2-L x/2*(-55648340))*(x 2-L x/2*(-55648340))-
    228*(x 3-L x/2*2)*(x 3-L x/2*2)=
    55956937*x 0*x 0-14232281*x 1*x 1-55648340*x 2*x 2-228*x 3*x 3-
      L x*(55956937*55956937*x 0-14232281*(-14232281)*x 1-
        55648340*(-55648340)*x 2-228*2*x 3)
  ring

public theorem shear_injective {L : Point →ₗ[ℚ] ℚ} (hn : L center≠2) :
    Function.Injective (shear L) := by
  intro x y he
  rw [shear_apply,shear_apply] at he
  have u := congrArg L he
  simp only [map_sub,map_smul,smul_eq_mul] at u
  have z : (L x-L y)*(2-L center)=0 := by linear_combination 2*u
  have ze := (mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr hn.symm)
  have e := sub_eq_zero.mp ze
  rw [e] at he
  simpa using congrArg (fun z : Point => z+(L y/2) • center) he

private theorem lorentz {x y : Point} (hx : bil x x=0) (hy : bil y y=0) (hxy : bil x y=0) :
    x=0 ∨ ∃ a : ℚ, y=a • x := by
  let w (i : Fin 4):=x 0*y i-y 0*x i
  have squared : 14232281*w 1^2+55648340*w 2^2+228*w 3^2=0 := by
    dsimp [bil,w] at hx hy hxy ⊢
    linear_combination -(x 0)^2*hy-(y 0)^2*hx+2*x 0*y 0*hxy
  have zeros : ∀ a b c : ℚ, 14232281*a^2+55648340*b^2+228*c^2=0 → a=0 ∧ b=0 ∧ c=0 := by
    intro a b c h
    have s0 : a^2=0 := by nlinarith only [h,sq_nonneg a,sq_nonneg b,sq_nonneg c]
    have s1 : b^2=0 := by nlinarith only [h,sq_nonneg a,sq_nonneg b,sq_nonneg c]
    have s2 : c^2=0 := by nlinarith only [h,sq_nonneg a,sq_nonneg b,sq_nonneg c]
    exact ⟨sq_eq_zero_iff.mp s0,sq_eq_zero_iff.mp s1,sq_eq_zero_iff.mp s2⟩
  by_cases hz : x 0=0
  · left
    have es : 14232281*(x 1)^2+55648340*(x 2)^2+228*(x 3)^2=0 := by
      unfold bil at hx; rw [hz] at hx; linear_combination -hx
    obtain ⟨u,v,w'⟩ := zeros _ _ _ es
    funext i; fin_cases i <;> first | exact hz | exact u | exact v | exact w'
  · right
    obtain ⟨u,v,w'⟩ := zeros _ _ _ squared
    refine ⟨y 0/x 0,?_⟩
    funext i
    change y i=y 0/x 0*x i
    field_simp
    fin_cases i
    · rfl
    · change y 1*x 0=y 0*x 1; dsimp [w] at u; linear_combination u
    · change y 2*x 0=y 0*x 2; dsimp [w] at v; linear_combination v
    · change y 3*x 0=y 0*x 3; dsimp [w] at w'; linear_combination w'

/-- Even three collinear points at parameters zero, one and infinity
on a nonsingular member cannot span a projective line. -/
public theorem no_line {L : Point →ₗ[ℚ] ℚ} (hn : L center≠2) {x y : Point}
    (hx : quadric L x=0) (hy : quadric L y=0) (hs : quadric L (x+y)=0) :
    x=0 ∨ ∃ a : ℚ, y=a • x := by
  rw [← shear_form] at hx hy hs
  rw [map_add] at hs
  have e : bil (shear L x) (shear L y)=0 := by
    unfold bil at hx hy hs ⊢; simp only [Pi.add_apply] at hs
    linear_combination (hs-hx-hy)/2
  rcases lorentz hx hy e with a | ⟨a,ha⟩
  · left; exact shear_injective hn (by simpa using a)
  · right; exact ⟨a,shear_injective hn (by simpa using ha)⟩

/-- If the normalized reverse polar ratio is r/s and the third point
is integral, the primitive denominator e of Q divides s. -/
public theorem ratio_denominator {P Q R : Fin 3 → ℤ} {e b r s : ℤ}
    (hprim : ∃ a c d f : ℤ, a*e+c*Q 0+d*Q 1+f*Q 2=1)
    (hratio : s*b=e*r) (hthird : ∀ i, b*P i-Q i=(2*b-e)*R i) : e∣s := by
  have scaled (i : Fin 3) : s*Q i=e*(r*P i-(2*r-s)*R i) := by
    linear_combination (P i-2*R i)*hratio-s*hthird i
  obtain ⟨a,c,d,f,h⟩ := hprim
  refine ⟨a*s+c*(r*P 0-(2*r-s)*R 0)+d*(r*P 1-(2*r-s)*R 1)+f*(r*P 2-(2*r-s)*R 2),?_⟩
  linear_combination c*scaled 0+d*scaled 1+f*scaled 2-s*h

end ThreeCubesResearch.SecantQuadrics114
