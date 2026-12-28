import Mathlib.Data.Rat.Defs
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Integer equations for the fractional parameter of the split pencil. -/
namespace ThreeCubesResearch.Dec27GE.Fractional

variable {A B C r c k w h v l N : ℤ}

theorem rational_identity (r c a : ℚ) :
    4*(c-3*r*a^2)^3+r^3+3*r*(-3*c*a+6*r*a^3)^2 =
      r^3-r*(3*c*a)^2+4*c^3 := by ring

theorem clear (hB : B ≠ 0) (hp : IsCoprime B A)
    (he : 3*r*A^3+3*h*A*B^2+v*B^3 = 0) :
    ∃ C l : ℤ, 3*r=C*B^2 ∧ 3*h+C*A^2=B*l ∧ v= -A*l := by
  have hd : B^2 ∣ 3*r := by
    apply (hp.pow (m := 2) (n := 3)).dvd_of_dvd_mul_left
    refine ⟨-3*h*A-v*B, ?_⟩
    linear_combination he
  obtain ⟨C,hC⟩ := hd
  have h₁ : A*(3*h+C*A^2)+v*B=0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hB)
    linear_combination he - A^3*hC
  have hl : B ∣ 3*h+C*A^2 := by
    apply hp.dvd_of_dvd_mul_left
    refine ⟨-v, ?_⟩
    linear_combination h₁
  obtain ⟨l,hl⟩ := hl
  refine ⟨C,l,by rw [hC,mul_comm],hl,?_⟩
  apply mul_left_cancel₀ hB
  linear_combination h₁ - A*hl

theorem transfer (x y : ℤ) (hs : x+y=r) (hd : x-y= -A*l)
    (hr : 3*r=C*B^2) (hc : 3*c=B*l+2*C*A^2) :
    108*(x^3+y^3+(c-C*A^2)^3)=C^3*B^6+27*c^2*(4*c-3*C*A^2) := by
  calc
    _ = (3*(x+y))^3+27*(3*(x+y))*(x-y)^2+108*(c-C*A^2)^3 := by ring
    _ = (C*B^2)^3+27*C*A^2*(B*l)^2+108*(c-C*A^2)^3 := by
      rw [hs,hd,hr]
      ring
    _ = _ := by rw [show B*l=3*c-2*C*A^2 by omega]; ring

def K (A B C c : ℤ) := 9*A*c-C*B^3
def W (A B C c : ℤ) := 18*C*K A B C c*A-108*c^2

theorem data (A B C c N : ℤ) (hn : N=C^3*B^6+27*c^2*(4*c-3*C*A^2)) :
    let k := K A B C c
    let w := W A B C c
    108*c^3-N=C*k*(k+2*C*B^3) ∧ c*w=C*k^2-N := by
  unfold K W
  rw [hn]
  dsimp [K]
  constructor <;> ring

theorem eliminate (h1 : 108*c^3-N=C*k*(k+2*C*B^3)) (h2 : c*w=C*k^2-N) :
    (N+C*k^2+2*C^2*k*B^3)*w^3=108*(C*k^2-N)^3 := by
  rw [show N+C*k^2+2*C^2*k*B^3=108*c^3 by linear_combination -h1, ← h2]
  ring

theorem divisor (h1 : 108*c^3-N=C*k*(k+2*C*B^3)) (h2 : c*w=C*k^2-N) :
    C*k ∣ N*(w^3+108*N^2) := by
  refine ⟨324*N^2*k-324*N*C*k^3+108*C^2*k^5-(k+2*C*B^3)*w^3,?_⟩
  linear_combination eliminate h1 h2

theorem expansion (hc : 3*c=B*l+2*C*A^2)
    (hn : N=C^3*B^6+27*c^2*(4*c-3*C*A^2)) :
    ∃ H J : ℤ, W A B C c = 135*c^2+B*H ∧ 2*N= -27*c^3-B*c*H+B^2*J := by
  refine ⟨-81*c*l-18*C^2*A*B^2,2*C^3*B^4-18*C^2*A*B*c,?_,?_⟩
  · unfold W K
    linear_combination -81*c*hc
  · linear_combination 2*hn+81*c^2*hc

theorem second (H J : ℤ) (hw : w=135*c^2+B*H)
    (hn : 2*N= -27*c^3-B*c*H+B^2*J) (hh : c*w=C*k^2-N) :
    B^2 ∣ 8*w^3+18900*N*C*k^2+62100*N^2 := by
  refine ⟨20250*B^2*J^2+8*B*H^3-31050*B*H*J*c+14040*H^2*c^2+182250*J*c^3,?_⟩
  calc
    _ = 8*w^3+9450*(2*N)*c*w+20250*(2*N)^2 := by linear_combination -18900*N*hh
    _ = _ := by rw [hw,hn]; ring

end ThreeCubesResearch.Dec27GE.Fractional

#print axioms ThreeCubesResearch.Dec27GE.Fractional.rational_identity
#print axioms ThreeCubesResearch.Dec27GE.Fractional.clear
#print axioms ThreeCubesResearch.Dec27GE.Fractional.transfer
#print axioms ThreeCubesResearch.Dec27GE.Fractional.data
#print axioms ThreeCubesResearch.Dec27GE.Fractional.eliminate
#print axioms ThreeCubesResearch.Dec27GE.Fractional.divisor
#print axioms ThreeCubesResearch.Dec27GE.Fractional.expansion
#print axioms ThreeCubesResearch.Dec27GE.Fractional.second
