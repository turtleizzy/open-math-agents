import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! A family of rational planes from the norm of a flex factor. -/
namespace ThreeCubesResearch.GEFlex

theorem transfer {a b p r s : ℚ} (hm : p*(a^3+b^3-1)=3*(a*r-b*s)) :
    let h := a^2-a*b+b^2
    let x := r-s-p*h
    let y := a*h*p-(2*a-b)*r+(a+b)*s
    let z := b*h*p-(a+b)*r+(-a+2*b)*s
    y+z=p ∧ x^3+y^3+z^3=(r-s)^3+3*p*h*r*s ∧
    3*h*x+(h^2+2*a-b)*y+(h^2+2*b-a)*z=0 := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination hm
  · linear_combination
      (a^2-a*b+b^2)*((p*(a^2-a*b+b^2))^2-3*(a^2-a*b+b^2)*p*(r-s)
        +3*(r^2-r*s+s^2))*hm
  · linear_combination (a^2-a*b+b^2)^2*hm

theorem binary {a b p r s : ℚ} (hm : p*(a^3+b^3-1)=3*(a*r-b*s)) :
    let h := a^2-a*b+b^2
    let k := r-s
    let m := (a^3+b^3-1)/3
    (a-b)^2*(k^3+3*p*h*r*s)=(a-b)^2*k^3+3*h*p*(m*p-a*k)*(m*p-b*k) := by
  have hr : ((a^3+b^3-1)/3)*p-b*(r-s)=(a-b)*r := by linear_combination hm/3
  have hs : ((a^3+b^3-1)/3)*p-a*(r-s)=(a-b)*s := by linear_combination hm/3
  dsimp only
  rw [hr,hs]
  ring

def N (a b : ℤ) := a^2-a*b+b^2

def A (a b f g : ℤ) := 3*g*N a b*f^2

def B (a b f g : ℤ) := g^3*N a b^2+(2*a-b)*f^3

def C (a b f g : ℤ) := g^3*N a b^2+(2*b-a)*f^3

def Base (a b f g : ℤ) := (g^3*N a b^2+(a+b)*f^3)^2-4*N a b*f^6

def Scale (a b f g : ℤ) := 9*N a b*(g^3*(a^3+b^3)-f^3)*f^3

def Disc (A B C : ℤ) := 3*(4*A^3*B^3-(C^3-A^3-B^3)^2)

set_option maxHeartbeats 2400000 in
theorem discriminant (a b f g : ℤ) :
    Disc (A a b f g) (B a b f g) (C a b f g) =
      Scale a b f g ^ 2 * Base a b f g := by
  unfold Disc A B C Scale Base N
  ring

theorem cyclic_example : Disc 684 217 721 = 182426904^2 := by
  unfold Disc
  norm_num

#print axioms transfer
#print axioms binary
#print axioms discriminant
#print axioms cyclic_example

end ThreeCubesResearch.GEFlex
