import Dec29QuadLiftBasis

/-! Plane coordinates and simultaneous reduction by a pair of tangent directions. -/
namespace ThreeCubesResearch.QuadLift

open Stride Splice

variable {A U V W : Vec}

theorem Pair.span (p : Pair A U V) (nz : A 0≠0) (x : polar W A=0) :
    ∃ d k l : ℤ, d≠0 ∧ d • W=mix k l U V := by
  have h : det U V W * A 0^2 =
      cross V W 0*polar U A+cross W U 0*polar V A+cross U V 0*polar W A := by
    simp [det,dot,cross,polar]
    ring
  rw [p.left,p.right,x,mul_zero,mul_zero,mul_zero,add_zero,add_zero] at h
  have e := (mul_eq_zero.mp h).resolve_right (pow_ne_zero 2 nz)
  obtain ⟨i,hn⟩ : ∃ i, cross U V i ≠ 0 := by
    by_contra! a
    exact p.independent (funext a)
  exact ⟨_,_,_,hn,decomposition e i⟩

theorem split_coord {d D k l q t a u v : ℤ} (e : d*(D*t-a)=k*u+l*v) :
    d*D*(t+q*(-(k/(d*D*q))*u+ -(l/(d*D*q))*v)) =
      d*a + k%(d*D*q)*u + l%(d*D*q)*v := by
  linear_combination e-u*Int.emod_add_mul_ediv k (d*D*q)-v*Int.emod_add_mul_ediv l (d*D*q)

#print axioms Pair.span
#print axioms split_coord

end ThreeCubesResearch.QuadLift
