import Dec30NXTFree

/-! A degree forty-two identity from the norm form of a polynomial Pell equation. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric.Degree42

def V (w : ℤ) := w^2-w+1

def P (w : ℤ) :=
  1459 - 5093*w + 12195*w^2 - 21756*w^3 + 30780*w^4
     - 35607*w^5 + 34430*w^6 - 28231*w^7 + 19755*w^8 - 11842*w^9 + 6068*w^10
     - 2637*w^11 + 960*w^12 - 285*w^13 + 66*w^14 - 11*w^15 + w^16

def Q (w : ℤ) :=
  1944 - 8748*w + 27459*w^2 - 65852*w^3 + 126128*w^4
     - 198962*w^5 + 264057*w^6 - 299340*w^7 + 293127*w^8 - 249811*w^9 + 186175*w^10
     - 121606*w^11 + 69581*w^12 - 34772*w^13 + 15077*w^14 - 5610*w^15 + 1761*w^16
     - 453*w^17 + 91*w^18 - 13*w^19 + w^20

def F (w : ℤ) := w*P w-243

def G (w : ℤ) := w*Q w-243

set_option maxHeartbeats 6500000 in
theorem identity (w : ℤ) :
    w^3*V w*F w^2+G w^2-V w^2*F w*G w=243*w := by
  unfold V F G P Q
  ring

variable {w f g : ℤ}

structure Data (w f g : ℤ) : Prop where
  hw : w%3=1
  i : F w=9*f
  j : G w=9*g
  r : 9 ∣ f-1
  s : 9 ∣ g+2-w

def A (w f : ℤ) := w^3*(V w*f^2)
def B (g : ℤ) := g^2
def C (w f g : ℤ) := -(V w)^2*f*g
def D (w f g : ℤ) := -w*V w*f*g

theorem Data.row (h : Data w f g) : Row (3*w) (A w f) (B g) (C w f g) (D w f g) := by
  constructor
  · have p := identity w
    rw [h.i,h.j] at p
    apply mul_left_cancel₀ (show (81:ℤ)≠0 by decide)
    unfold A B C
    linear_combination p
  unfold A B C D
  ring

#print axioms identity
#print axioms Data.row
end Toric.Degree42

end ThreeCubesResearch.NX
