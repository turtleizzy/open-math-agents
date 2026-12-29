import Dec29OrbitPoint

/-! A polynomial family with zero coefficient and zero right hand side in the linear test. -/
namespace ThreeCubesResearch.FOrbit

open EisensteinResidual QuadraticAlgebra

def A (j : ℤ) : Eis := ⟨3*j^2-j-1,j-1⟩
def B (j : ℤ) : Eis := ⟨-3*j^2-2*j-1,-3*j^2-j-1⟩
def C (j : ℤ) : Eis := ⟨-3*j^2-j+1,-3*j^2+j⟩

theorem free (j L : ℤ) :
    let a := A j
    let b := B j
    let c := C j
    tr (a*b)+c.norm=0 ∧ step (a*b)=1 ∧
    a.norm+tr (b*c)=0 ∧ step (offset a b c)-(a^2*c).im=0 ∧
    level L (a*b).re (mixed a b c) =
      L^3+3*(3*j-9*j^4)*L+54*j^6-27*j^3+2 := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    simp [A,B,C,tr,step,offset,level,mixed,norm_formula,pow_two] <;> ring

theorem free_level (j L : ℤ) :
    SumOfThreeCubes.IsSumOfThreeCubes
      (L^3+3*(3*j-9*j^4)*L+54*j^6-27*j^3+2) := by
  obtain ⟨i,s,d,e,h⟩ := free j L
  rw [←h]
  exact one i s (by rw [d,e,zero_mul])

theorem free_shift (j k : ℤ) :
    SumOfThreeCubes.IsSumOfThreeCubes (k^3+(3*j*k+2)*(3*j*k+1)) := by
  convert free_level j (k+3*j^2) using 1
  ring

theorem scaled (k H e p q : ℤ) (hk : k≠0)
    (hp : H*(H-2*e)^3=9*k^3*p) (hq : H*(H-2*e)^2=3*k^2*q) :
    k^3+e*H*(H-e)=(e+p)^3+(k-q)^3+(H-e-p)^3 := by
  apply mul_left_cancel₀ (show 81*k^6≠0 by exact mul_ne_zero (by decide) (pow_ne_zero 6 hk))
  have u : 81*k^6*p^2=(H*(H-2*e)^3)^2 := by rw [hp];ring
  have v : 27*k^6*q^3=(H*(H-2*e)^2)^3 := by rw [hq]; ring
  have w : 9*k^4*q^2=(H*(H-2*e)^2)^2 := by rw [hq];ring
  linear_combination -3*H*u + 3*v - 27*k^3*w + 27*k^3*H*(e*2-H)*hp - 81*k^6*hq

#print axioms free
#print axioms free_level
#print axioms free_shift
#print axioms scaled

end ThreeCubesResearch.FOrbit
