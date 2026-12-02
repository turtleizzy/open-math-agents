import CubicCancellation
import Mathlib.RingTheory.Polynomial.Wronskian
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.NumberTheory.FLT.Three

/-! A cubic chart with a cubic denominator and three individually coprime
numerators cannot have linearly dependent numerators. -/
noncomputable section
namespace ThreeCubesResearch.CubicGapWronskian
open Polynomial
private theorem not_rational {K : Type*} [Field K] [CharZero K] {x y z : K}
    (xn : x≠0) (yn : y≠0) (zn : z≠0) (fermat : x^3+y^3+z^3=0)
    (r s : ℚ) (a : x=(r:K)*z) (b : y=(s:K)*z) : False := by
  have rn : r≠0 := by rintro rfl; simp_all
  have sn : s≠0 := by rintro rfl; simp_all
  have e : ((r:K)^3+(s:K)^3+1)*z^3=0 := by rw [a,b] at fermat; linear_combination fermat
  have eqn : r^3+s^3+1=0 := by exact_mod_cast (mul_eq_zero.mp e).resolve_right (pow_ne_zero _ zn)
  exact (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree) r s (-1) rn sn (by norm_num) (by linarith)

private theorem not_rational_squares {K : Type*} [Field K] [CharZero K] {x y z : K}
    (xn : x≠0) (yn : y≠0) (zn : z≠0) (fermat : x^3+y^3+z^3=0)
    (a b : ℚ) (hx : x^2=(a:K)*z^2) (hy : y^2=(b:K)*z^2) : False := by
  have an : (a:K)≠0 := by intro h; rw [h,zero_mul] at hx; exact pow_ne_zero 2 xn hx
  have bn : (b:K)≠0 := by intro h; rw [h,zero_mul] at hy; exact pow_ne_zero 2 yn hy
  have line : (a:K)*x+(b:K)*y+z=0 := by
    apply (mul_eq_zero.mp (show ((a:K)*x+(b:K)*y+z)*z^2=0 by
      linear_combination fermat-x*hx-y*hy)).resolve_right (pow_ne_zero _ zn)
  have sq : (a:K)^2*x^2+2*a*x*z+z^2=(b:K)^2*y^2 := by
    linear_combination ((a:K)*x+z-(b:K)*y)*line
  have eq : (2*(a:K)*x-((b:K)^3-1-(a:K)^3)*z)*z=0 := by
    linear_combination sq-(a:K)^2*hx+(b:K)^2*hy
  let r := (b^3-1-a^3)/(2*a)
  have rx : x=(r:K)*z := by
    dsimp [r]; push_cast; field_simp; linear_combination (mul_eq_zero.mp eq).resolve_right zn
  let s := -(a*r+1)/b
  have ry : y=(s:K)*z := by
    rw [rx] at line; dsimp [s]; push_cast; field_simp; linear_combination line
  exact not_rational xn yn zn fermat r s rx ry

private theorem proportional {x y : ℚ[X]} (yn : y≠0) (hw : wronskian x y=0) :
    ∃ r : ℚ, x=C r*y := by
  obtain ⟨a,b,ea,eb,unit⟩ := extract_gcd x y
  let g := gcd x y
  change x=g*a at ea
  change y=g*b at eb
  have gn : g≠0 := by intro z; simp [z] at eb; exact yn eb
  have bn : b≠0 := by rintro rfl; simp at eb; exact yn eb
  have cp : IsCoprime a b := (gcd_isUnit_iff _ _).mp unit
  have eq : g^2*wronskian a b=0 := by rw [ea,eb] at hw; simpa [wronskian,derivative_mul] using (show g^2*wronskian a b=0 by
    dsimp [wronskian] at hw ⊢; rw [derivative_mul,derivative_mul] at hw; linear_combination hw)
  obtain ⟨da,db⟩ := cp.wronskian_eq_zero_iff.mp ((mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ gn))
  have ac := eq_C_of_derivative_eq_zero da
  have bc := eq_C_of_derivative_eq_zero db
  have b0 : b.coeff 0≠0 := by intro z; rw [z,map_zero] at bc; exact bn bc
  refine ⟨a.coeff 0/b.coeff 0,?_⟩
  rw [ea,eb,show C (a.coeff 0/b.coeff 0)* (g*b) = g*(C (a.coeff 0/b.coeff 0)*b) by ring]
  congr 1
  conv_rhs => rw [bc]
  simp only [coeff_C_zero]
  rw [←map_mul,div_mul_cancel₀ _ b0]
  exact ac

/-- No rational plane through the affine origin contains the entire chart.
The denominator has degree three, and the plane coefficient of the last
numerator is assumed nonzero here. Cyclically reindexing covers every plane. -/
theorem no_relation {D x y z : ℚ[X]} {n a b c : ℚ} (irr : Irreducible D)
    (degree : D.natDegree=3) (xd : x.natDegree≤3) (yd : y.natDegree≤3)
    (cx : IsCoprime D x) (cy : IsCoprime D y) (cz : IsCoprime D z)
    (surface : x^3+y^3+z^3=C n*D^3)
    (cn : c≠0) (rel : C a*x+C b*y+C c*z=0) : False := by
  let : Fact (Irreducible D) := ⟨irr⟩
  let K := AdjoinRoot D
  let f := AdjoinRoot.mk D
  have fc (r : ℚ) : f (C r)=(r:K) := by simp [f,K]
  have fd : f D=0 := AdjoinRoot.mk_self
  have nz (p : ℚ[X]) (hp : IsCoprime D p) : f p≠0 := by
    intro h; have bad := hp.map f; rw [fd,h] at bad; simpa using bad
  have xn := nz x cx
  have yn := nz y cy
  have zn := nz z cz
  have fermat : (f x)^3+(f y)^3+(f z)^3=0 := by
    simpa only [map_add,map_mul,map_pow,fd,zero_pow (by decide : 3≠0),mul_zero] using congrArg f surface
  have cn' : (c:K)≠0 := by exact_mod_cast cn
  by_cases zero : wronskian x y=0
  · obtain ⟨r,rx⟩ := proportional (fun eq => yn (by simp [eq])) zero
    have eqn : (a:K)*f x+(b:K)*f y+(c:K)*f z=0 := by simpa only [map_add,map_mul,map_zero,fc] using congrArg f rel
    have fx : f x=(r:K)*f y := by simpa only [map_mul,fc] using congrArg f rx
    have fz : f z=(-(a*r+b)/c:ℚ)*f y := by rw [fx] at eqn; push_cast; field_simp; linear_combination eqn
    exact not_rational xn zn yn (by linear_combination fermat) r (-(a*r+b)/c) fx fz
  have der : x^2*derivative x+y^2*derivative y+z^2*derivative z=C n*D^2*derivative D := by
    have e := congrArg derivative surface
    simp only [derivative_add,derivative_pow,derivative_C_mul] at e
    have h : (3:ℚ[X]) * (x^2*derivative x+y^2*derivative y+z^2*derivative z-C n*D^2*derivative D)=0 := by
      norm_num at e
      rw [show C (3:ℚ)=(3:ℚ[X]) by exact map_ofNat _ _] at e
      linear_combination e
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by norm_num))
  have dr : C a*derivative x+C b*derivative y+C c*derivative z=0 := by
    simpa only [derivative_add,derivative_C_mul,derivative_zero] using congrArg derivative rel
  have force (Q : ℚ[X]) (h : D^2∣wronskian x y*Q) : f Q=0 := by
    apply AdjoinRoot.mk_eq_zero.mpr
    by_contra no
    have cp := (irr.isCoprime_or_dvd Q).resolve_right no
    have dvd := (cp.pow_left (m:=2)).dvd_of_dvd_mul_right h
    have high := natDegree_le_of_dvd dvd zero
    rw [natDegree_pow,degree] at high
    have low := natDegree_wronskian_lt_add zero
    omega
  have xeq := force (C c*x^2-C a*z^2) (by
    refine ⟨C c*C n*(D*derivative y-y*derivative D),?_⟩
    dsimp [wronskian]
    linear_combination C c*derivative y*surface-C c*y*der-z^2*derivative y*rel+z^2*y*dr
  )
  have yeq := force (C c*y^2-C b*z^2) (by
    refine ⟨C c*C n*(x*derivative D-D*derivative x),?_⟩
    dsimp [wronskian]
    linear_combination C c*x*der-C c*derivative x*surface+z^2*derivative x*rel-z^2*x*dr
  )
  simp only [map_sub,map_mul,map_pow,fc,sub_eq_zero] at xeq yeq
  apply not_rational_squares xn yn zn fermat (a/c) (b/c)
  · push_cast; field_simp; linear_combination xeq
  · push_cast; field_simp; linear_combination yeq

#print axioms no_relation
end ThreeCubesResearch.CubicGapWronskian
