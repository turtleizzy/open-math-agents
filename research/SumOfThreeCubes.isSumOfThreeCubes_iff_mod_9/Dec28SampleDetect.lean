import Dec28SampleFrame
import Mathlib.Tactic.LinearCombination

/-! A nonzero sampled relation has a visible quadratic coefficient after dividing its values. -/
namespace ThreeCubesResearch.SampleHeight

open Matrix

variable {r h : W} {F : Forms} {q : T} {t : ℤ}

def Cut (r : W) (F : Forms) (t : ℤ) (q : T) (h : W) :=
  ∀ i, (F *ᵥ q) i = (r i - t)*h i

theorem truncate {v : W} (hv : ∀ j, v (2,j)=0) :
    ∃ a b : T, v=pack a b 0 := by
  refine ⟨fun j => v (0,j),fun j => v (1,j),?_⟩
  funext ⟨k,j⟩
  fin_cases k <;> simp [pack,hv]

theorem Cut.detect (e : Cut r F t q h) (d : (sample r F).det≠0) (nq : q≠0) :
    ∃ j : Fin 3, ((sample r F).adjugate *ᵥ h) (2,j) ≠ 0 := by
  by_contra! z
  obtain ⟨a,b,eq⟩ := truncate z
  have base := reconstruct r F h
  rw [eq] at base
  have g : pack ((sample r F).det • q) 0 0 = pack ((-t) • a) (a-t • b) b := by
    apply unique d
    funext i
    have l := congrFun base i
    rw [unpack,mulVec_zero,Pi.zero_apply,Pi.smul_apply,smul_eq_mul] at l
    rw [unpack,unpack,mulVec_sub,mulVec_zero,mulVec_smul,mulVec_smul,mulVec_smul]
    simp only [Pi.sub_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,e i]
    linear_combination (t-r i)*l
  apply nq
  funext j
  have u : (sample r F).det*q j= -t*a j := congrFun g (0,j)
  have v : (0:ℤ)=a j-t*b j := congrFun g (1,j)
  have w : (0:ℤ)=b j := congrFun g (2,j)
  exact (mul_eq_zero.mp (show (sample r F).det*q j=0 by rw [←w] at v;rw [u];simp at v;rw [←v];ring)).resolve_left d

#print axioms Cut.detect

end ThreeCubesResearch.SampleHeight
