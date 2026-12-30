import Dec30QCProjQuad

/-! The projected equation recovers all three scalar identities independently of other coefficients. -/
namespace ThreeCubesResearch.QC

namespace Proj

open NormGrid EisensteinResidual QuadraticAlgebra FX.Unitary Cox

variable {n c b u v : ℤ} {q γ : Eis} {j : Data} {T : Vec ℤ}

theorem coeffs (hb : b ≠ 0) (hc : c ≠ 0)
    (h : delta (sc b (sc c (delta (read n (scalar γ)) (read n (sc W (liftE T))))))
        (sc (b^2) (read n (sc (W-1) (scalar (u:Eis)))))=
      read n (turn (sc c (delta (scalar v) (sc b T))))) :
    T.t=0 ∧ b*u=c*(-T.r+γ.im) ∧ v=b*(γ.re+γ.im) := by
  rw [read_scalar,read_W,read_diff,read_turn] at h
  have r := congrArg Vec.r h
  have s := congrArg Vec.s h
  have t := congrArg Vec.t h
  simp only [delta,sc,scalar] at r s t
  refine ⟨mul_left_cancel₀ (mul_ne_zero hb hc) ?_,mul_left_cancel₀ hb ?_,
    mul_left_cancel₀ hc ?_⟩
  · linear_combination t
  · linear_combination -r
  · linear_combination -s-3*r

theorem outputs (h : Quad n c q j) (hb : q.norm ≠ 0) (hc : c ≠ 0) :
    let γ := column n q j
    let T := row n j
    T.t=0 ∧ q.norm*N n j.A=c*(-T.r+γ.im) ∧ N n j.D=q.norm*(γ.re+γ.im) :=
  coeffs hb hc (project h)

theorem cube_scaled (h : Quad n c q j) (hb : q.norm ≠ 0) (hc : c ≠ 0) :
    let γ := column n q j
    γ.re^3+(-(row n j).r)^3+γ.im^3=n*(mark n j)^3 := by
  obtain ⟨ht,_,hd⟩ := outputs h hb hc
  have e : N n (row n j)=((column n q j).re+(column n q j).im)*(column n q j).norm := by
    rw [row,norm_mul,norm_R,hd]
    unfold column
    rw [map_mul,norm_star]
    ring
  have r : lineVec (-(row n j).r) (mark n j)=row n j := by
    apply Vec.ext <;> simp [lineVec,ht,mark]
  apply cube
  rw [r]
  exact e

#print axioms outputs
#print axioms cube_scaled

end Proj

end ThreeCubesResearch.QC
