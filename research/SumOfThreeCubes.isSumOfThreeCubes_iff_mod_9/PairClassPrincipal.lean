import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Exact norm identities for the pair-sum cubic and its auxiliary Pell equation. -/
namespace ThreeCubesResearch.PairClassPrincipal

theorem norm_shift (d t : ℚ) :
    (d^2 + 2*d*t)^2 - d*(d^3-456) = 4*d*(114+d*t*(d+t)) := by ring

theorem norm_eight (d : ℤ) :
    (d^2-16*d)^2-d*(d^3-456) = -8*d*(2*d-19)*(2*d+3) := by ring

theorem split_cubic (u v T : ℤ) :
    (T-u)*(T-v)*(T+u+v) = T^3-(u^2+u*v+v^2)*T+u*v*(u+v) := by ring

theorem split_discriminant (u v : ℤ) :
    ((u-v)*(u+2*v)*(2*u+v))^2 = 4*(u^2+u*v+v^2)^3-27*(u*v*(u+v))^2 := by ring

theorem pell_conic {j L P Q : ℚ}
    (h : L*(P^2-57*(57-2*j^3)*Q^2) = 114*j*(114-j^3)) :
    (L*P*Q)^2 = 57*(57-2*j^3)*(L*Q^2)^2 + 114*j*(114-j^3)*(L*Q^2) := by
  linear_combination (L*Q^2)*h

theorem tangent_section {j d Y : ℚ} (hd : d ≠ 0) (hH : 57-j^3 ≠ 0)
    (hY : Y^2 = 57*(57-2*j^3)*d^2 + 114*j*(114-j^3)*d) :
    let H := 57-j^3
    let w := (114-j^2*d)/(2*H)
    let t := ((d-2*j)*Y/(H*d)-d)/2
    114 + d*t*(d+t) = 2*H*w^3 := by
  dsimp
  field_simp
  ring_nf
  rw [hY]
  ring

theorem bad_prime_resultant (j : ℤ) :
    114^3-456*j^6=456*(57-j^3)*(57+j^3) := by ring

theorem tangent_resultant (j : ℤ) :
    (-(114*j*(114-j^3)))^3 - 456*(57*(57-2*j^3))^3 =
      1481544*(j^3-57)*(j^3+57)^3 := by ring

theorem compact_pell_seed :
    (243135567561:ℤ)^2-470193*354576881^2 = 3648 ∧
    (-2105:ℤ)*354576881^2 = -264650629356043578905 := by norm_num

theorem compact_cube_residue :
    (-264650629356043578905:ℤ) ∣ 203544374725677030919^3-114 := by
  refine ⟨-31864299999785920516834383681603760567469, ?_⟩
  norm_num

theorem fiber_205_rational_point :
    let x : ℚ := 95070894951027240029/199017612877811200
    let y : ℚ := -54272284311075944029/199017612877811200
    let z : ℚ := -88912407595307/199344537920
    x+y=205 ∧ x^3+y^3+z^3=114 := by norm_num

theorem fiber_205_auxiliary :
    let d : ℚ := 205
    let w : ℚ := -2178726913/455731605
    let Y : ℚ := 28553607462157343/679495823055
    Y^2=d*(d^3-456)+8*d*w^3 := by norm_num

#print axioms fiber_205_rational_point
#print axioms fiber_205_auxiliary
#print axioms compact_pell_seed
#print axioms compact_cube_residue
#print axioms tangent_resultant
#print axioms norm_shift
#print axioms norm_eight
#print axioms split_discriminant
#print axioms pell_conic
#print axioms tangent_section
#print axioms bad_prime_resultant
end ThreeCubesResearch.PairClassPrincipal
