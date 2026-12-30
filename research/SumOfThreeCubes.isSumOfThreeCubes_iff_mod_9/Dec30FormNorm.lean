import Dec30FormReal

/-! The determinant in a commuting pair is a cubic norm. -/
namespace ThreeCubesResearch.Form

open Matrix ICN.Hessian

set_option maxHeartbeats 2300000

def blockL (t a b c d e f : ℤ) : M ℤ := !![0,a,b;t,c,d;0,e,f]
def blockR (t b g d h f j : ℤ) : M ℤ := !![0,b,g;0,d,h;t,f,j]

theorem det_norm (t a b c d e f g h j x y z : ℤ)
    (hc : Commute (blockL t a b c d e f) (blockR t b g d h f j)) :
    (x • (t • (1 : M ℤ)) + y • blockL t a b c d e f + z • blockR t b g d h f j).det =
      prodForm e (2*f-c) (j-2*d) h (t*x+f*y+d*z) y z := by
  have aux (i j : I) := congrArg (fun m : M ℤ => m i j) hc.eq
  have ha := aux 2 1
  have hb := aux 1 1
  have hg := aux 1 2
  simp [blockL,blockR] at ha hb hg
  simp only [det_fin_three,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  simp [blockL,blockR]
  unfold prodForm
  linear_combination y*(-d*y*z+f*y^2-h*z^2+j*y*z+t*x*y)*ha +
    (-c*y^2*z+e*y^3+h*z^3-j*y*z^2-2*t*x*y*z)*hb -
      z*(c*y*z+d*z^2-e*y^2-f*y*z+t*x*z)*hg

#print axioms det_norm

end ThreeCubesResearch.Form
