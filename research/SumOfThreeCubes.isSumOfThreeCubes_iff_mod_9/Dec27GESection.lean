import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Field.Rat

/-! A rational section of the cubic with linear error times the pair sum squared. -/
namespace ThreeCubesResearch.Dec27GE.Section

def U (a b t : ℚ) := a + b*t + t^2
def g (a b h : ℚ) := b^2-a+3*h
def G (N a b h t : ℚ) :=
  3 * (a^2 + 2*N*b + (2*a*b + N)*t + g a b h*t^2)
def K (N a b h t : ℚ) :=
  3 * (2*a*b + N) + 6*g a b h*t
def c (a h : ℚ) := 3*(h-a)
def M (N b h : ℚ) := h^2 - N*b
def A (N b h : ℚ) := 27*N^2 - 216*N*b^3 - 648*N*b*h + 108*h^3 + 1
def T (N b h t : ℚ) := 9*(M N b h*t - N*(b^2-h))

theorem square (N a b h t : ℚ) :
    U a b t ^ 2 + c a h*t^2 =
      G N a b h t / 3 - (2*b+t)*(N-t^3) := by
  unfold U c G g
  ring

theorem pole (N a b h t : ℚ) (ha : 324*M N b h*a = A N b h) :
    3*K N a b h t ^ 2 + 1 + 4*c a h ^ 3 = 36*g a b h*G N a b h t := by
  unfold K G g c
  unfold M A at ha
  linear_combination -ha

theorem linear (N a b h t : ℚ) :
    U a b t * K N a b h t + c a h ^ 2*t - (2*b+t)*G N a b h t +
      3*g a b h*(N-t^3) = T N b h t := by
  unfold U K c G g T M
  ring

def X (N a b h t d : ℚ) := 2*U a b t + K N a b h t*d

theorem identity (N a b h t d : ℚ) (ha : 324*M N b h*a = A N b h)
    (hd : d*G N a b h t = N-t^3) :
    ((d+X N a b h t d)/2)^3 + ((d-X N a b h t d)/2)^3 + (t+c a h*d)^3 =
      N + 3*T N b h t*d^2 := by
  have hu := square N a b h t
  have ht := linear N a b h t
  have hk := pole N a b h t ha
  rw [← hd] at hu ht
  unfold X
  linear_combination 3*d*hu + d^3/4*hk + 3*d^2*ht + hd

theorem transfer (n w a b h t d : ℚ) (hw : w ≠ 0)
    (ha : 324*M (n*w^3) b h*a = A (n*w^3) b h)
    (ht : M (n*w^3) b h*t = n*w^3*(b^2-h))
    (hd : d*G (n*w^3) a b h t = n*w^3-t^3) :
    ((d+X (n*w^3) a b h t d)/(2*w))^3 + ((d-X (n*w^3) a b h t d)/(2*w))^3 +
      ((t+c a h*d)/w)^3 = n := by
  have he := identity (n*w^3) a b h t d ha hd
  have hT : T (n*w^3) b h t = 0 := by
    unfold T
    rw [ht, sub_self, mul_zero]
  rw [hT, mul_zero, zero_mul, add_zero] at he
  field_simp
  linear_combination 8*he

#print axioms square
#print axioms pole
#print axioms linear
#print axioms identity
#print axioms transfer

end ThreeCubesResearch.Dec27GE.Section
