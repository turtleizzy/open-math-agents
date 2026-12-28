import Dec28SpinForms

/-! A single scalar test on the two exact quadratics. The determinant may differ from one. -/
namespace ThreeCubesResearch.Spin
open Matrix Dec26GCMatrix NormGrid

open EisensteinResidual QuadraticAlgebra SumOfThreeCubes
open ResidualTransfer (Rel)

def error (n : ℤ) (L K : Eis) : ℤ :=
  n*(K.norm-1)-polar (K-1) (L^3)

theorem error_polar (n : ℤ) (L K : Eis) :
    2*error n L K=polar (K-1) ((n:Eis)*(K+1)-2*L^3) := by
  simp [error,polar,norm_formula,pow_succ]
  ring

theorem error_divides {n m : ℤ} {L K : Eis} (hc : Rel m K 1) :
    m ∣ error n L K := by
  have e : error n L K ≡ error n L 1 [ZMOD m] :=
    ((hc.norm.sub (Int.ModEq.refl _)).mul_left n).sub
      (polar_congr (hc.sub (Rel.refl _)) (Rel.refl _))
  simpa [error,polar] using e.symm.dvd

theorem norm_shift (n : ℤ) (L K : Eis) :
    ((n:Eis)*K-L^3).norm =
      n^2 - n*traceCube L + L.norm^3 + n*error n L K := by
  simp [error,polar,norm_formula,pow_succ,traceCube]
  ring

def total (n : ℤ) (L h u v : Eis) : ℤ := (R n (vec n L h u v)).s

variable {n m : ℤ} {L h u v : Eis}

theorem trace_error (hn : n≠0) (e0 : lowForm n L h u v=0)
    (e1 : highForm n L h u v= -2) :
    let s := total n L h u v
    s^3+6*L.norm*s+traceCube L-9*n = error n L (detForm n L h u v) := by
  have hl : (R n (vec n L h u v)).r = L.norm := by
    have h0 := low_identity n 1 L h u v
    simpa [e0,sub_eq_zero] using h0
  have hh : (R n (vec n L h u v)).t = -2 := e1
  have hc : N (n:Eis) (vec n L h u v) = n*detForm n L h u v - L^3 := by
    have hc' := det_identity n 1 L h u v
    simp only [Int.cast_one,one_mul,one_pow] at hc'
    linear_combination hc'
  have hg := norm_R n (vec n L h u v)
  rw [hc,norm_shift,N,hl,hh] at hg
  change (R n (vec n L h u v)).s^3+6*L.norm*(R n (vec n L h u v)).s+traceCube L-9*n = _
  apply mul_left_cancel₀ hn
  linear_combination hg

theorem recover_error (hn : n≠0) (e0 : lowForm n L h u v=0)
    (e1 : highForm n L h u v= -2)
    (he : polar (detForm n L h u v-1) ((n:Eis)*(detForm n L h u v+1)-2*L^3)=0) :
    IsSumOfThreeCubes n := by
  rw [← error_polar] at he
  have hh := trace_error hn e0 e1
  have ht : (total n L h u v)^3+6*L.norm*total n L h u v+traceCube L=9*n := by
    dsimp only at hh
    linarith
  obtain ⟨x,y,z,hx,_⟩ := recover ht
  exact ⟨x,y,z,hx⟩

end ThreeCubesResearch.Spin
