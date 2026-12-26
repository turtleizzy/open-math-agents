import Dec26GridCubic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.NormNum

/-! Lifting a pair of real coefficient equations and a prescribed
cubic norm simultaneously at three. Divide the norm derivative by
three before solving the three linearized equations. -/
namespace ThreeCubesResearch.TriLift
open NormGrid

def lin (n u v w : ℤ) := 2*u*v+n*w^2
def quad (u v w : ℤ) := 2*u*w+v^2
def cub (n u v w : ℤ) := N n ⟨u,v,w⟩
def dl (n u v w a b c : ℤ) := 2*(v*a+u*b+n*w*c)
def dq (u v w a b c : ℤ) := 2*(w*a+v*b+u*c)
def dc (n u v w a b c : ℤ) :=
  (u^2-n*v*w)*a+n*(v^2-u*w)*b+n*(n*w^2-u*v)*c

def Class (n L u v w : ℤ) : Prop :=
  (L:ZMod 3)=1 ∧ (u:ZMod 3)=1 ∧ (w:ZMod 3)=1 ∧
    (((n:ZMod 3)=0 ∧ (v:ZMod 3)= -1) ∨ ((n:ZMod 3)=2 ∧ (v:ZMod 3)=1))

theorem invert {n L u v w : ℤ} (h : Class n L u v w) (e f g : ℤ) :
    ∃ a b c : ℤ, 3∣e+dl n u v w a b c ∧ 3∣f+dq u v w a b c ∧
      3∣g+L*dc n u v w a b c := by
  obtain ⟨hL,hu,hw,⟨hn,hv⟩|⟨hn,hv⟩⟩ := h
  · refine ⟨-g,e-g,e+f,?_,?_,?_⟩
    all_goals
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
      simp only [dl,dq,dc]
      push_cast
      simp only [hL,hu,hw,hn,hv]
      ring_nf <;> simp [show (3:ZMod 3)=0 by decide]
  · refine ⟨g-(e-f),f-g,e-f,?_,?_,?_⟩
    all_goals
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
      simp only [dl,dq,dc]
      push_cast
      simp only [hL,hu,hw,hn,hv]
      ring_nf
      simp [show (3:ZMod 3)=0 by decide]

theorem step {m n L P u v w : ℤ} (hm : 3∣m) (h : Class n L u v w)
    (h1 : m ∣ lin n u v w-1) (h2 : m ∣ quad u v w)
    (h3 : 3*m ∣ L*cub n u v w-P) :
    ∃ x y z : ℤ, Class n L x y z ∧ 3*m ∣ lin n x y z-1 ∧ 3*m ∣ quad x y z ∧
        3*(3*m) ∣ L*cub n x y z-P := by
  obtain ⟨e,he⟩ := h1
  obtain ⟨f,hf⟩ := h2
  obtain ⟨g,hg⟩ := h3
  obtain ⟨a,b,c,⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩⟩ := invert h e f g
  obtain ⟨s,rfl⟩ := hm
  refine ⟨u+3*s*a,v+3*s*b,w+3*s*c,?_,?_,?_,?_⟩
  · have ht : (3:ZMod 3)=0 := by decide
    simpa [Class,ht] using h
  · refine ⟨i+s*lin n a b c,?_⟩
    unfold lin at he ⊢
    unfold dl at hi
    linear_combination he+3*s*hi
  · refine ⟨j+s*quad a b c,?_⟩
    unfold quad at hf ⊢
    unfold dq at hj
    linear_combination hf+3*s*hj
  · refine ⟨k+L*s*(dc n a b c u v w+s*cub n a b c),?_⟩
    unfold cub N at hg ⊢
    unfold dc at hk ⊢
    linear_combination hg+9*s*hk

#print axioms step
end ThreeCubesResearch.TriLift
