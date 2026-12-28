import Dec28BalanceRow
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Absolute values of Eisenstein integers and the three complex
factors of the cubic norm. -/
namespace ThreeCubesResearch.CubicBalance.CREstimate
open NormGrid EisensteinResidual QuadraticAlgebra

noncomputable section

def w : ℂ := ⟨-1/2, Real.sqrt 3 / 2⟩

theorem w_sq : w^2+w+1=0 := by
  apply Complex.ext <;> simp [w,sq] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]

theorem w_cube : w^3=1 := by linear_combination (w-1)*w_sq

def emb : Eis →+* ℂ where
  toFun a := a.re + (a.im:ℂ)*w
  map_zero' := by simp
  map_one' := by simp
  map_add' a b := by simp;ring
  map_mul' a b := by
    simp only [re_mul,im_mul]
    push_cast
    linear_combination -(a.im:ℂ)*(b.im:ℂ)*w_sq

theorem norm_emb (a : Eis) : ‖emb a‖^2=(a.norm:ℝ) := by
  rw [norm_formula,Complex.sq_norm,Complex.normSq_apply]
  simp [emb,w]
  linear_combination (a.im:ℝ)^2/4 * Real.sq_sqrt (by norm_num : (0:ℝ)≤3)

theorem sum_abs (a : Eis) : |(a.re:ℝ)+a.im|≤2*‖emb a‖ := by
  have e := norm_emb a
  rw [norm_formula] at e
  push_cast at e
  rw [abs_le]
  constructor <;> nlinarith [norm_nonneg (emb a),sq_nonneg ((a.re:ℝ)-a.im)]

theorem split_norm (a b c : ℂ) :
    (a+b+c)*(a+b*w+c*w^2)*(a+b*w^2+c*w)=a^3+b^3+c^3-3*a*b*c := by
  have h : (a+b*w+c*w^2)*(a+b*w^2+c*w)=a^2+b^2+c^2-a*b-a*c-b*c := by
    have rw4 : w^4=w := by rw [show (4:ℕ)=3+1 by decide,pow_succ,w_cube,one_mul]
    calc
      _ = a^2+(a*b+a*c)*(w^2+w)+(b^2+c^2)*w^3+b*c*(w^4+w^2) := by ring
      _ = _ := by rw [w_cube,rw4];linear_combination (a*b+a*c+b*c)*w_sq
  rw [mul_assoc,h]
  ring

theorem cubic_prod {n z : ℂ} (e : z^3=n) (P : Vec ℂ) :
    N n P=ev z P*ev (z*w) P*ev (z*w^2) P := by
  rw [←e]
  have ww : (w^2)^2=w := by rw [←pow_mul,show (2*2:ℕ)=3+1 by decide,pow_succ,w_cube,one_mul]
  simp only [N,ev,mul_pow,ww]
  linear_combination -split_norm P.r (P.s*z) (P.t*z^2)

def lifted (P : Vec Eis) : Vec ℂ := ⟨emb P.r,emb P.s,emb P.t⟩

theorem lifted_norm (n : ℤ) (P : Vec Eis) :
    emb (N (n:Eis) P)=N (n:ℂ) (lifted P) := by simp [lifted,N,map_ofNat]

theorem lifted_Z (n : ℤ) (P : Vec ℤ) :
    ((N n P:ℤ):ℂ)=N (n:ℂ) (lifted (liftE P)) := by simp [lifted,liftE,N]

theorem triple_bound {x y z : ℂ} {a e : ℝ}
    (pa : 0≤a) (small : e≤a) (hx : ‖x-a‖≤e) (hy : ‖y-a‖≤e)
    (hz : ‖z-a‖≤e) : ‖x*y*z-(a:ℂ)^3‖≤7*e*a^2 := by
  have hn : ‖(a:ℂ)‖=a := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg pa]
  have up {b : ℂ} (u : ‖b-a‖≤e) : ‖b‖≤2*a := by
    have g := norm_add_le (b-a) (a:ℂ)
    rw [sub_add_cancel,hn] at g
    linarith
  calc
    _ = ‖(x-a)*y*z+a*(y-a)*z+(a:ℂ)^2*(z-a)‖ := by congr 1;ring
    _ ≤ ‖(x-a)*y*z‖ + ‖a*(y-a)*z‖ + ‖(a:ℂ)^2*(z-a)‖ := norm_add₃_le ..
    _ ≤ e*(2*a)*(2*a) + a*e*(2*a) + a^2*e := by
      have pe := (_root_.norm_nonneg _).trans hx
      simp only [_root_.norm_mul,norm_pow,hn]
      gcongr <;> first | exact up hy | exact up hz
    _ = _ := by ring

#print axioms norm_emb
#print axioms cubic_prod
#print axioms triple_bound
end
end ThreeCubesResearch.CubicBalance.CREstimate
