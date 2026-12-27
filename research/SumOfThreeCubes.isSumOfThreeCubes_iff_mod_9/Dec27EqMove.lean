import Dec27EqUniversal

/-! Integral unipotent orbits. The common test varies quadratically. -/
namespace ThreeCubesResearch.EqualTests
open Matrix Dec26GCMatrix

def g (h c : ℤ) : Mat := !![1,-h-c,2*h-c; 0,1+h,h; 0,-h,1-h]
def invG (h c : ℤ) := g (-h) (3*h^2-c)

theorem inv_g (h c : ℤ) :
    invG h c * g h c = 1 ∧ g h c * invG h c = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [invG,g,one_apply,mul_apply,Fin.sum_univ_three] <;> ring

theorem move {n e t : ℤ} {U : Mat} (u : Row n e U)
    (G I : Mat) (hi : I*G=1)
    (a : (G*U*I*M 1 0 0).trace=t)
    (b : (G*U*I*M 0 1 0).trace=t)
    (c : (G*U*I*M 0 0 1).trace=t) : Row n t (G*U*I) := by
  refine ⟨?_,?_,?_,a,b,c⟩
  · rw [det_mul, mul_comm, det_mul, ←mul_assoc, ←det_mul, hi,det_one, one_mul, u.level]
  · rw [trace_mul_comm, ←mul_assoc, hi, one_mul, u.zero]
  · rw [←mul_assoc, ←mul_assoc, mul_assoc (G*U) I, hi,mul_one, mul_assoc G,
      trace_mul_comm, ←mul_assoc, hi, one_mul, u.sq]

def offset (j h : ℤ) := h*(9*h^2*rad j-108*h*j^2+117*h*j-39*h-18*j^2-6*j+7)

def test (a b h : ℤ) : ℤ := a*h^2 + b*h + 1

set_option maxHeartbeats 700000

theorem move_seed (j u h : ℤ) :
    Row (base j^3+rad j*(3*u-2)) (test (27*rad j) (9*(2*j-1)) h)
      (g h (offset j h)*seed j u*invG h (offset j h)) := by
  apply move (progression j u) _ _ (inv_g _ _).1 <;>
    simp [trace_fin_three, M, seed, g, invG, offset, test, rad] <;> ring

def evenOffset (h : ℤ) := -h*(36*h^2-78*h-5)

theorem move_even (u h : ℤ) :
    Row (-6*(u+1)) (test 108 0 h)
      (g (2*h) (evenOffset h)*evenSeed u*invG (2*h) (evenOffset h)) := by
  apply move (even_progression u) _ _ (inv_g _ _).1 <;>
    simp [trace_fin_three, M, evenSeed, g, invG, evenOffset, test] <;> ring

#print axioms inv_g
#print axioms move
#print axioms move_seed
#print axioms move_even

end ThreeCubesResearch.EqualTests
