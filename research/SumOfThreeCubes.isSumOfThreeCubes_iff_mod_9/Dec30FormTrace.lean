import Dec30FormTest

/-! The discriminant as a determinant of a trace pairing. -/
namespace ThreeCubesResearch.Form

open Matrix ICN.Hessian
set_option maxHeartbeats 2200000

def gram (P : I → M ℤ) : M ℤ := Matrix.of fun i j => (P i * P j).trace

theorem trace_block (t a b c d e f g h j : ℤ)
    (hc : Commute (blockL t a b c d e f) (blockR t b g d h f j)) :
    (gram ![t • (1 : M ℤ),blockL t a b c d e f,blockR t b g d h f j]).det =
      t^2*discr e (2*f-c) (j-2*d) h := by
  have aux (i j : I) := congrArg (fun m : M ℤ => m i j) hc.eq
  have ha := aux 2 1
  have hb := aux 1 1
  have hg := aux 1 2
  simp [blockL,blockR] at ha hb hg
  have he : gram ![t • (1 : M ℤ),blockL t a b c d e f,blockR t b g d h f j] =
      !![3*t^2,c*t+f*t,d*t+j*t;
        c*t+f*t,c^2-2*c*f+4*d*e-2*e*j+3*f^2,c*d-d*f+3*e*h+f*j;
        d*t+j*t,c*d-d*f+3*e*h+f*j,-2*c*h+3*d^2-2*d*j+4*f*h+j^2] := by
    have ht : t • (1 : M ℤ)=!![t,0,0;0,t,0;0,0,t] := by
      ext i l
      rw [Matrix.smul_apply]
      fin_cases i <;> fin_cases l <;> simp
    rw [ht]
    ext i l
    fin_cases i <;> fin_cases l <;>
      simp [gram,Matrix.trace,Fin.sum_univ_three,blockL,blockR] <;> linarith
  rw [he]
  simp [det_fin_three,discr]
  ring

theorem gram_det {T : I → M ℤ} (hs : Symmetric T) (hk : quartic T=0) :
    (gram (piece T)).det = (T 0).det^2*discT T := by
  have h0 : piece T 0=(T 0).det • (1 : M ℤ) := adjugate_mul (T 0)
  have h : piece T=![piece T 0,piece T 1,piece T 2] := by
    funext i
    fin_cases i <;> rfl
  have hc := commute_of_quartic hs hk
  rw [block_left hs,block_right hs] at hc
  conv_lhs => rw [h,h0,block_left hs,block_right hs]
  exact trace_block _ _ _ _ _ _ _ _ _ _ hc

#print axioms gram_det

end ThreeCubesResearch.Form
