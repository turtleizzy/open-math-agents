import Dec28XSIndependent
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-! Two independent rational tangent directions force algebraic coordinates. -/
namespace ThreeCubesResearch.XS.Sparse

variable {x y z S : ℚ_[2]} {n a b c p q r : ℤ}

theorem scaled_product (ex : S*x^2=n*a) (ey : S*y^2=n*b) :
    IsAlgebraic ℚ (S*x*y) := by
  apply IsAlgebraic.of_pow (by decide : 0<2)
  rw [show (S*x*y)^2=S*x^2*(S*y^2) by ring,ex,ey]
  exact ((isAlgebraic_intCast _).mul (isAlgebraic_intCast _)).mul
    ((isAlgebraic_intCast _).mul (isAlgebraic_intCast _))

theorem scaled_square (hs : S=a*x+b*y+c*z)
    (ex : S*x^2=n*a) (ey : S*y^2=n*b) (ez : S*z^2=n*c) : IsAlgebraic ℚ (S^2*x) := by
  rw [show S^2*x=a*(S*x*x)+b*(S*x*y)+c*(S*x*z) by rw [hs]; ring]
  exact (((isAlgebraic_intCast _).mul (scaled_product ex ex)).add
    ((isAlgebraic_intCast _).mul (scaled_product ex ey))).add
      ((isAlgebraic_intCast _).mul (scaled_product ex ez))

theorem scaled_cube (hs : S=a*x+b*y+c*z)
    (ex : S*x^2=n*a) (ey : S*y^2=n*b) (ez : S*z^2=n*c) : IsAlgebraic ℚ S := by
  apply IsAlgebraic.of_pow (by decide : 0<3)
  have sx := scaled_square hs ex ey ez
  have sy := scaled_square (show S=b*y+c*z+a*x by linear_combination hs) ey ez ex
  have sz := scaled_square (show S=c*z+a*x+b*y by linear_combination hs) ez ex ey
  rw [show S^3=a*(S^2*x)+b*(S^2*y)+c*(S^2*z) by rw [hs]; ring]
  exact (((isAlgebraic_intCast _).mul sx).add ((isAlgebraic_intCast _).mul sy)).add
    ((isAlgebraic_intCast _).mul sz)

theorem quotient (hs : S≠0) (alg : IsAlgebraic ℚ S) (ex : S*x^2=n*a) :
    IsAlgebraic ℚ x := by
  apply IsAlgebraic.of_pow (by decide : 0<2)
  rw [show x^2=n*(a:ℚ_[2])/S from (eq_div_iff hs).mpr (by rwa [mul_comm])]
  rw [←mem_algebraicClosure_iff]
  exact div_mem (mem_algebraicClosure_iff.mpr
    ((isAlgebraic_intCast _).mul (isAlgebraic_intCast _)))
    (mem_algebraicClosure_iff.mpr alg)

theorem algebraic_normal (hn : n≠0) (nonzero : a≠0 ∨ b≠0 ∨ c≠0)
    (hs : S=a*x+b*y+c*z) (ex : S*x^2=n*a) (ey : S*y^2=n*b) (ez : S*z^2=n*c) :
    IsAlgebraic ℚ x ∧ IsAlgebraic ℚ y ∧ IsAlgebraic ℚ z := by
  have nz : S≠0 := by
    intro e
    have nn : (n:ℚ_[2])≠0 := by exact_mod_cast hn
    simp only [e,zero_mul] at ex ey ez
    have kill {k : ℤ} (d : 0=(n:ℚ_[2])*k) : k=0 := by
      exact_mod_cast (mul_eq_zero.mp d.symm).resolve_left nn
    exact nonzero.elim (· (kill ex)) (fun d => d.elim (· (kill ey)) (· (kill ez)))
  have alg := scaled_cube hs ex ey ez
  exact ⟨quotient nz alg ex,quotient nz alg ey,quotient nz alg ez⟩

theorem algebraic_pair (hn : n ≠ 0)
    (indep : b*r-c*q ≠ 0 ∨ c*p-a*r ≠ 0 ∨ a*q-b*p ≠ 0)
    (ev : a*x^2+b*y^2+c*z^2=0) (ew : p*x^2+q*y^2+r*z^2=0)
    (h : x^3+y^3+z^3=n) :
    IsAlgebraic ℚ x ∧ IsAlgebraic ℚ y ∧ IsAlgebraic ℚ z := by
  refine algebraic_normal hn indep rfl ?_ ?_ ?_
  · push_cast
    linear_combination
      ((b:ℚ_[2])*r-c*q)*h + (q*z-r*y)*ev + (c*y-b*z)*ew
  · push_cast
    linear_combination
      ((c:ℚ_[2])*p-a*r)*h + (r*x-p*z)*ev + (a*z-c*x)*ew
  · push_cast
    linear_combination
      ((a:ℚ_[2])*q-b*p)*h + (p*y-q*x)*ev + (b*x-a*y)*ew

#print axioms algebraic_pair
end ThreeCubesResearch.XS.Sparse
