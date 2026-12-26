import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Integral two-pair shifts on prescribed incoming residuals. -/

namespace ThreeCubesResearch.Dec26DescentPairShift

/-- The two pair sums are h and d. The old input pair stays fixed. -/
theorem pair_shift {A B D w x y z h d V T : ℤ}
    (hold : A^3+B^3=27*D) (hx : x+y=h) (hv : x-y=V)
    (ht : z+w=T) (hz : z-w=d)
    (hn : h^3+d^3+3*h*V^2+3*d*T^2=4*D) :
    (27*(w^3+D)=A^3+B^3+(3*w)^3) ∧ w^3+D=x^3+y^3+z^3 := by
  refine ⟨by linear_combination -hold,?_⟩
  subst h V T d
  apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
  linear_combination -hn

/-- In the unit-pair-sum branch the affine condition is an integral quadratic norm. -/
theorem quadratic_return {s U A B w V T v x0 : ℤ}
    (hs : A+B=9*s) (hu : A-B=U)
    (hV : V=2*v) (hT : T=2*w-s)
    (hn : 3*(T^2-2*V^2)=-(U^2+20*s^2))
    (hx : x0=s+v) :
    A^3+B^3+(3*w)^3=27*(x0^3+(s-v)^3+(w-s)^3) := by
  subst x0 V T U
  have hsum : 4*(A^3+B^3)=(A+B)^3+3*(A+B)*(A-B)^2 := by ring
  rw [hs] at hsum
  apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
  linear_combination hsum + 27*s*hn

theorem pell_two (T V : ℤ) :
    (3*T+4*V)^2-2*(2*T+3*V)^2=T^2-2*V^2 := by ring

theorem pell_six (U V : ℤ) :
    (5*U+12*V)^2-6*(2*U+5*V)^2=U^2-6*V^2 := by ring

theorem exceptional_seed :
    (11:ℤ)^3 + (-2:ℤ)^3=27*49 ∧
    (2:ℤ)^3+49=4^3+(-2:ℤ)^3+1 ∧
    (3:ℤ)*(3^2-2*6^2) = -(13^2+20) := by norm_num

/-- All four cubes representing a residue four have the same signed unit residue. -/
theorem hard_from_four {D w x y z : ℤ} (h : D+w^3=x^3+y^3+z^3)
    (hd : (D : ZMod 9)=4 ∨ (D : ZMod 9)=-4) :
    ((D+w^3 : ℤ) : ZMod 9)=3 ∨ ((D+w^3 : ℤ) : ZMod 9)=-3 := by
  have finite : ∀ w x y z : ZMod 9,
      ((4+w^3=x^3+y^3+z^3 → 4+w^3=3) ∧
      (-4+w^3=x^3+y^3+z^3 → -4+w^3=-3)) := by decide
  have hh := congrArg (fun n : ℤ => (n : ZMod 9)) h
  push_cast at hh ⊢
  rcases hd with hd|hd <;> rw [hd] at hh ⊢
  · exact Or.inl ((finite _ _ _ _).1 hh)
  · exact Or.inr ((finite _ _ _ _).2 hh)

theorem split_return {c U A B w V T x y e : ℤ}
    (hs : A+B=27*c) (hu : A-B=U) (hV : x-y=V) (hxy : x+y=-c)
    (hT : T=2*w+c*e^2)
    (hn : 3*((e*T)^2-V^2)=3*U^2+(730-e^6)*c^2) :
    A^3+B^3+(3*w)^3=27*(x^3+y^3+(w+c*e^2)^3) := by
  subst V U T
  have hsum : 4*(A^3+B^3)=(A+B)^3+3*(A+B)*(A-B)^2 := by ring
  rw [hs] at hsum
  have hsub : 4*(x^3+y^3)=(x+y)^3+3*(x+y)*(x-y)^2 := by ring
  rw [hxy] at hsub
  apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
  linear_combination hsum - 27*hsub - 27*c*hn

theorem odd_seed {c U T V : ℤ}
    (ht : 16*T^2=(U^2+222*c^2+1)^2) (hv : 2*V=U^2+222*c^2-1) :
    3*((2*T)^2-V^2)=3*U^2+(730-2^6)*c^2 := by
  apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
  linear_combination 3*ht - 3*(2*V+(U^2+222*c^2-1))*hv

theorem even_seed {c U T V C u : ℤ}
    (hc : c=2*C) (hu : U=2*u) (ht : T^2=(u^2+243*C^2+1)^2)
    (hv : V=u^2+243*C^2-1) :
    3*(T^2-V^2)=3*U^2+(730-1)*c^2 := by
  subst c U V
  linear_combination 3*ht

end ThreeCubesResearch.Dec26DescentPairShift

#print axioms ThreeCubesResearch.Dec26DescentPairShift.pair_shift
#print axioms ThreeCubesResearch.Dec26DescentPairShift.quadratic_return
#print axioms ThreeCubesResearch.Dec26DescentPairShift.pell_two
#print axioms ThreeCubesResearch.Dec26DescentPairShift.pell_six
#print axioms ThreeCubesResearch.Dec26DescentPairShift.exceptional_seed
#print axioms ThreeCubesResearch.Dec26DescentPairShift.hard_from_four
#print axioms ThreeCubesResearch.Dec26DescentPairShift.split_return
#print axioms ThreeCubesResearch.Dec26DescentPairShift.odd_seed
#print axioms ThreeCubesResearch.Dec26DescentPairShift.even_seed
