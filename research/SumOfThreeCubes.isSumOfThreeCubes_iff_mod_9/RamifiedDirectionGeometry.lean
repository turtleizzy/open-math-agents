import RamifiedPrimeDirectionSquare
import FixedSourceTangentQuartic

/-! The safe choice between two congruent-direction tests, and the geometry
of the square cover above the fixed target-nine surface. -/
namespace ThreeCubesResearch.RamifiedDirectionGeometry
open FixedSourceTangentQuartic
variable {K : Type*} [Field K]

theorem safe_swap (a b c u v w : K) (safe : (a-b)*((a+b)^3+4*c^3)≠0)
    (hu : u≠0) (hw : w≠0) (sum : C u v w=0) :
    B a b c u v w≠0 ∨ B a b c v u w≠0 := by
  by_contra! bad
  have d : (a-b)*(u-v)*(u+v)=0 := by
    dsimp [B] at bad; linear_combination bad.1-bad.2
  have ab := left_ne_zero_of_mul safe
  have ob := right_ne_zero_of_mul safe
  rcases mul_eq_zero.mp d with uv | uv
  · have eq := (mul_eq_zero.mp uv).resolve_left ab
    have h := sub_eq_zero.mp eq
    subst v
    have w3 : w^3= -2*u^3 := by dsimp [C] at sum; linear_combination sum
    have b0 : (a+b)*u^2= -c*w^2 := by dsimp [B] at bad; linear_combination bad.1
    have rel := congrArg (fun z:K => z^3) b0
    change ((a+b)*u^2)^3=(-c*w^2)^3 at rel
    have w6 := congrArg (fun z:K => z^2) w3
    change (w^3)^2=(-2*u^3)^2 at w6
    apply (mul_ne_zero ob (pow_ne_zero 6 hu))
    linear_combination rel-c^3*w6
  · have vw : v= -u := by linear_combination uv
    have no : w^3=0 := by dsimp [C] at sum; rw [vw] at sum; linear_combination sum
    exact (pow_ne_zero 3 hw) no

theorem branch (a b c u v w d z : K) (level : C u v w=9*d^3)
    (sq : z^2=3*quartic a b c u v w) :
    (z-3*B a b c u v w)*(z+3*B a b c u v w)= -108*A a b c u v w*d^3 := by
  dsimp only [quartic] at sq
  linear_combination sq-12*A a b c u v w*level

theorem fixed_ratio (a b c u v w d t : K) :
    (2*t*u+a*d)^2*a+(2*t*v+b*d)^2*b+(2*t*w+c*d)^2*c =
    4*t*(t*B a b c u v w+d*A a b c u v w+3*t^2*d^2)+(C a b c-12*t^3)*d^2 := by
  dsimp [B,A,C]; ring

#print axioms safe_swap
#print axioms branch
#print axioms fixed_ratio
end ThreeCubesResearch.RamifiedDirectionGeometry
