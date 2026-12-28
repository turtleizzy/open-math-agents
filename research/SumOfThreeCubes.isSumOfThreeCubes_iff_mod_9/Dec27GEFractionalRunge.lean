import Dec27GEFractional
import Mathlib.Data.ZMod.Basic

/-! Two integer equations with leading forms of degrees five and two. -/

namespace ThreeCubesResearch.Dec27GE.Fractional

variable {C k B w c N Y : ℤ}

def R (N C k B Y : ℤ) :=
  N*(Y*B^2-61236*N^2)+2*C^2*k*B^3*(Y*B^2-62100*N^2)

theorem first_remainder
    (he : (N+C*k^2+2*C^2*k*B^3)*w^3=108*(C*k^2-N)^3)
    (hy : 8*w^3+18900*N*C*k^2+62100*N^2=B^2*Y) :
    R N C k B Y =
      k^2*C*(37800*B^3*C^2*N*k-B^2*Y+864*C^2*k^4+16308*C*N*k^2+83592*N^2) := by
  unfold R
  linear_combination 8*he - (N+C*k^2+2*C^2*k*B^3)*hy

def Znum (N C k B Y : ℤ) :=
  1728*61236*N^5*C^2*B*k-N^2*Y^2*B^2+61236*N^4*Y

theorem second_remainder (hr : k^2 ∣ R N C k B Y) :
    k^2 ∣ Znum N C k B Y := by
  obtain ⟨m,hm⟩ := hr
  refine ⟨-N*Y*m+2*C^2*B*(Y*B^2-864*N^2)*(k*m-2*C^2*B^3*(Y*B^2-62100*N^2)),?_⟩
  unfold R at hm
  unfold Znum
  linear_combination (-N*Y+2*C^2*B*(Y*B^2-864*N^2)*k)*hm

def quintic (N C Y k B : ℤ) := 432*C*k^5+18900*N*C*k^2*B^3-Y*B^5

theorem leading_forms
    (h1 : 108*c^3-N=C*k*(k+2*C*B^3)) (h2 : c*w=C*k^2-N)
    (hy : 8*w^3+18900*N*C*k^2+62100*N^2=B^2*Y) :
    2*C^2*k*quintic N C Y k B =
      -124200*B^3*C^2*N^2*k+B^2*C*Y*k^2+B^2*N*Y-16308*C^2*N*k^4-
        83592*C*N^2*k^2-61236*N^3 ∧
    ∃ Z : ℤ, Z*k^2-1728*61236*N^5*C^2*B*k+N^2*Y^2*B^2=61236*N^4*Y := by
  have he := first_remainder (eliminate h1 h2) hy
  have hr : k^2 ∣ R N C k B Y := by
    rw [he,mul_assoc]
    exact dvd_mul_right ..
  constructor
  · unfold R at he
    unfold quintic
    linear_combination -he
  · obtain ⟨Z,hZ⟩ := second_remainder hr
    unfold Znum at hZ
    exact ⟨Z,by linear_combination -hZ⟩

theorem exceptional_field :
    ∀ x : ZMod 13, 10*x^6+4*x^5+8*x^4+8*x^3+x^2+x+10 ≠ 0 := by
  decide +kernel

end ThreeCubesResearch.Dec27GE.Fractional

#print axioms ThreeCubesResearch.Dec27GE.Fractional.first_remainder
#print axioms ThreeCubesResearch.Dec27GE.Fractional.second_remainder
#print axioms ThreeCubesResearch.Dec27GE.Fractional.leading_forms
#print axioms ThreeCubesResearch.Dec27GE.Fractional.exceptional_field
