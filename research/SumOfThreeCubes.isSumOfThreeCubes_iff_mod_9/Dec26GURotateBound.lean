import Dec26GURotateHesse

/-! On each primitive Hesse cubic, a successful secant determinant divides
an integer depending only on the two parameters of the cubic. -/
namespace ThreeCubesResearch.GURotateSecant.Hesse

private def PairSpan (d x u : ℤ) := ∃ r s : ℤ, u = r*d+s*x

namespace PairSpan

variable {d x y u v a : ℤ}

private theorem mul (hu : PairSpan d x u) (hv : PairSpan d y v) :
    PairSpan d (x*y) (u*v) := by
  obtain ⟨r,s,e⟩ := hu
  obtain ⟨t,z,f⟩ := hv
  exact ⟨r*v+s*x*t,s*z,by rw [e,f]; ring⟩

private theorem remove (hu : PairSpan d x (a*u)) (h : IsCoprime a x) :
    PairSpan d x u := by
  obtain ⟨r,s,e⟩ := hu
  obtain ⟨t,z,f⟩ := h
  exact ⟨t*r,t*s+z*u,by linear_combination t*e-u*f⟩

private theorem finish (hu : PairSpan d x u) (hx : d∣x) : d∣u := by
  obtain ⟨r,s,e⟩ := hu
  rw [e]
  exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right hx s)

end PairSpan

variable {n a b c t : ℤ}

theorem coprime (e : E n a b c t = 0) (ab : IsCoprime a b) (ob : IsCoprime 2 b) :
    IsCoprime (n*c^3) a ∧ IsCoprime (n*c^3) b := by
  constructor
  · obtain ⟨u,v,h⟩ := (show IsCoprime (b^3) a from ab.symm.pow_left)
    exact ⟨u,v+u*H a b c t,by unfold E at e; linear_combination h+u*e⟩
  · obtain ⟨u,v,h⟩ := ob.mul_left (show IsCoprime (a^3) b from ab.pow_left)
    exact ⟨-u,v+u*(b^2-9*a*c*t),by unfold E H at e; linear_combination h-u*e⟩

private theorem first (e : E n a b c t = 0) (ca : IsCoprime (n*c^3) a) :
    PairSpan (J n a b c t) a (27*t^3-n) := by
  have h : IsCoprime c a := (IsCoprime.pow_left_iff (by decide : 0<3)).mp ca.of_mul_left_right
  have k : IsCoprime (n*c^4) a := ca.of_mul_left_left.mul_left h.pow_left
  apply PairSpan.remove _ k
  refine ⟨1,-6*a*b^2*t^2-27*c*t^3*H a b c t+n*c*(a^2+6*b*c*t),?_⟩
  unfold J E H at *
  linear_combination 27*c*t^3*e

private theorem second (e : E n a b c t = 0) (cb : IsCoprime (n*c^3) b) :
    PairSpan (J n a b c t) n (3*t^2) := by
  have k : IsCoprime (b^5) n := cb.of_mul_left_left.symm.pow_left
  apply PairSpan.remove _ k
  refine ⟨a,3*b^2*t^2*c^3+a^2*c*(a^2+6*b*c*t)+a*n*c^4,?_⟩
  unfold J E H at *
  linear_combination -3*b^2*t^2*e

private theorem term (e : E n a b c t = 0) :
    PairSpan (J n a b c t) (n*c^3+b^3) ((b^4*c)*(6*t*(a^2+4*b*c*t))) := by
  refine ⟨4*a*c^2,3*b*c*t*(a^2+4*b*c*t)+a*(3*a*b*c*t+2*n*c^3),?_⟩
  unfold J E H at *
  linear_combination (a*(3*a*b*c*t+2*n*c^3)-3*b*c*t*(a^2+4*b*c*t))*e

private theorem last (e : E n a b c t = 0) (cb : IsCoprime (n*c^3) b) :
    PairSpan (J n a b c t) (n*c^3+b^3) (384*t*(n-t^3)) := by
  have hb : IsCoprime b (n*c^3+b^3) := by
    obtain ⟨i,j,h⟩ := cb
    exact ⟨j-i*b^2,i,by linear_combination h⟩
  have hc : IsCoprime c (n*c^3+b^3) := by
    have h : IsCoprime c b :=
      (IsCoprime.pow_left_iff (by decide : 0<3)).mp cb.of_mul_left_right
    obtain ⟨i,j,h⟩ := (show IsCoprime c (b^3) from h.pow_right)
    exact ⟨i-j*n*c^2,j,by linear_combination h⟩
  have k : IsCoprime (b^4*c) (n*c^3+b^3) := hb.pow_left.mul_left hc
  obtain ⟨i,j,h⟩ := (term e).remove k
  have k' : IsCoprime (b^3*c^3) (n*c^3+b^3) := hb.pow_left.mul_left hc.pow_left
  apply PairSpan.remove _ k'
  let L := 9*a*(a^3-8*b^3)-(a^4-4*a^2*b*c*t+16*b^2*c^2*t^2)
  refine ⟨i*L,j*L+6*t*(4*a^3+32*b^3),?_⟩
  unfold E H at e
  dsimp [L]
  linear_combination (9*a*(a^3-8*b^3)-(a^4-4*a^2*b*c*t+16*b^2*c^2*t^2))*h -
    24*t*(a^3-8*b^3)*e

theorem bound (e : E n a b c t = 0) (ab : IsCoprime a b) (ob : IsCoprime 2 b)
    (d : J n a b c t∣A n a b c) :
    J n a b c t ∣ 1152*t^3*(n-t^3)*(27*t^3-n) := by
  obtain ⟨ca,cb⟩ := coprime e ab ob
  have h := (((first e ca).mul (second e cb)).mul (last e cb)).finish d
  rwa [show 1152*t^3*(n-t^3)*(27*t^3-n) =
    (27*t^3-n)*(3*t^2)*(384*t*(n-t^3)) by ring]

#print axioms coprime
#print axioms bound
end ThreeCubesResearch.GURotateSecant.Hesse
