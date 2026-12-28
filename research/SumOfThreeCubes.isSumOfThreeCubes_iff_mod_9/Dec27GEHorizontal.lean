import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The horizontal tangent and its exact integral plane lattice. -/
namespace ThreeCubesResearch.Dec27GE.Horizontal

theorem primitive_plane (a b c d n : ℤ) (h : a^3+b^3+c^3=n*d^3)
    (hab : IsCoprime a b) :
    (∃ x y : ℤ, d*(a^2*x+b^2*y)=a^3+b^3) ↔ d ∣ c^3 := by
  constructor
  · rintro ⟨x,y,e⟩
    refine ⟨n*d^2-(a^2*x+b^2*y), ?_⟩
    linear_combination h + e
  · rintro ⟨u,hu⟩
    have hc : IsCoprime (a^2) (b^2) := by
      rw [sq, sq]
      exact (hab.mul_left hab).mul_right (hab.mul_left hab)
    obtain ⟨k,l,e⟩ := hc
    refine ⟨k*(n*d^2-u), l*(n*d^2-u), ?_⟩
    linear_combination d*(n*d^2-u)*e - h + hu

theorem direction (a b r : ℤ) :
    (a+b^2*r)^3+(b-a^2*r)^3 =
       (a^3+b^3)*(1-r^2*((a^3-b^3)*r-3*a*b)) := by ring

def Q (a b : ℤ) := a^2-a*b+b^2

theorem norm_ne {a b : ℤ} (h : IsCoprime a b) : Q a b ≠ 0 := by
  intro e
  unfold Q at e
  have ha : a=0 := by nlinarith [sq_nonneg (a-b), sq_nonneg b]
  have hb : b=0 := by nlinarith [sq_nonneg (a-b), sq_nonneg a]
  obtain ⟨i,j,hij⟩ := h
  simp [ha,hb] at hij

theorem lattice (a b s x y : ℤ) (hab : IsCoprime a b) :
    a^2*x+b^2*y=s*Q a b ↔
    ∃ k r : ℤ, x=a*k+b*r ∧ y=b*k+(b-a)*r ∧ s=(a+b)*k+b*r := by
  constructor
  · intro h
    have ha : IsCoprime (Q a b) a := by
      have e : Q a b = b*b+a*(a-b) := by unfold Q; ring
      rw [e]
      exact (hab.symm.mul_left hab.symm).add_mul_left_left (a-b)
    have hb : IsCoprime (Q a b) b := by
      have e : Q a b = a*a+b*(b-a) := by unfold Q; ring
      rw [e]
      exact (hab.mul_left hab).add_mul_left_left (b-a)
    have hk : Q a b ∣ (a-b)*x+b*y := by
      apply hb.dvd_of_dvd_mul_left
      refine ⟨s-x,?_⟩
      unfold Q at *
      linear_combination h
    have hl : Q a b ∣ a*x+(b-a)*y := by
      apply ha.dvd_of_dvd_mul_left
      refine ⟨s-y,?_⟩
      unfold Q at *
      linear_combination h
    obtain ⟨k,ek⟩ := hk
    obtain ⟨l,el⟩ := hl
    refine ⟨k,l-k,?_ ,?_,?_⟩
    · apply mul_left_cancel₀ (norm_ne hab)
      unfold Q at *
      linear_combination (a-b)*ek + b*el
    · apply mul_left_cancel₀ (norm_ne hab)
      unfold Q at *
      linear_combination a*ek + (b-a)*el
    · apply mul_left_cancel₀ (norm_ne hab)
      unfold Q at *
      linear_combination a*ek + b*el - h
  · rintro ⟨k,r,rfl,rfl,rfl⟩
    unfold Q
    ring

theorem factor (a b k r : ℤ) :
    (a*k+b*r)^3+(b*k+(b-a)*r)^3 =
      Q a b*((a+b)*k+(2*b-a)*r)*(k^2+k*r+r^2) := by
  unfold Q
  ring

theorem lattice_sum (a b k r : ℤ) :
    (a*k+b*r)+(b*k+(b-a)*r) =
      3*((a+b)*k+b*r)-(a+b)*(2*k+r) := by ring

theorem horizontal (a b s k r x y z n : ℤ) (hs : s=(a+b)*k+b*r)
    (hx : x=a*k+b*r) (hy : y=b*k+(b-a)*r)
    (h : x^3+y^3+z^3=n) :
    (a+b)^2*(z^3-n)+s^3*Q a b =
      Q a b*r^2*((a^3-b^3)*r-3*s*a*b) := by
  subst s x y
  unfold Q
  linear_combination (a+b)^2*h

end ThreeCubesResearch.Dec27GE.Horizontal

#print axioms ThreeCubesResearch.Dec27GE.Horizontal.primitive_plane
#print axioms ThreeCubesResearch.Dec27GE.Horizontal.direction
#print axioms ThreeCubesResearch.Dec27GE.Horizontal.lattice
#print axioms ThreeCubesResearch.Dec27GE.Horizontal.factor
#print axioms ThreeCubesResearch.Dec27GE.Horizontal.lattice_sum
#print axioms ThreeCubesResearch.Dec27GE.Horizontal.horizontal
