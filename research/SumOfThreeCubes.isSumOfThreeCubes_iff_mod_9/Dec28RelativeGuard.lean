import Dec28RelativeFrame
import Dec28RelativeWindow

/-! The polynomial to avoid and its nonvanishing in a sufficiently large split row. -/
namespace ThreeCubesResearch.CubicBalance

open CRSplit

def rawC (n k : ℤ) := k^4+8*n*k
def rawD (n k : ℤ) := 4*(k^3-n)
def guardValue (n C D : ℤ) := C*(D*A n C D)
def rawGuard (n k : ℤ) := guardValue n (rawC n k) (rawD n k)
def curve (a b c i : ℤ) := a*i^2+b*i+c

variable {n k C D e : ℤ} {M : ℕ}

theorem frame_for_row (h : Full.TargetRow n 1 1 0 0 M k) (big : 80*(|n| +2)<k) :
    Framed n k := by
  apply framed big (fun p pp d => (h.support p pp d).1)
  obtain ⟨u,v,q⟩ := h.cop
  exact ⟨-v,u+v*k^2,by linear_combination q⟩

theorem Frame.guard_eq (f : Frame n k C D e) :
    rawGuard n k=e^5*guardValue n C D := by
  unfold rawGuard rawC rawD
  rw [←f.c,←f.d]
  unfold guardValue A
  ring

theorem guard_nonzero (h : Full.TargetRow n 1 1 0 0 M k) (big : 80*(|n| +2)<k) :
    rawGuard n k ≠ 0 := by
  obtain ⟨C,D,e,U,f,q⟩ := frame_for_row h big
  rw [f.guard_eq]
  exact mul_ne_zero (pow_ne_zero _ f.pos.ne')
    (mul_ne_zero q.cpos.ne' (mul_ne_zero q.dpos.ne' q.anonzero))

open Polynomial in
theorem guard_poly (n a b c : ℤ) :
    ∃ F : ℤ[X], ∀ i : ℤ, F.eval i=rawGuard n (curve a b c i) := by
  let k : ℤ[X] := Polynomial.C a*X^2+Polynomial.C b*X+Polynomial.C c
  let x := k^4+Polynomial.C (8*n)*k
  let y := Polynomial.C (4:ℤ)*(k^3-Polynomial.C n)
  refine ⟨x*(y*(x^3+Polynomial.C n*y^3)),?_⟩
  intro i
  simp only [x,y,k,rawGuard,rawC,rawD,guardValue,A,curve,
    eval_mul,eval_sub,eval_add,eval_pow,eval_X,eval_C]

#print axioms guard_poly
#print axioms guard_nonzero

end ThreeCubesResearch.CubicBalance
