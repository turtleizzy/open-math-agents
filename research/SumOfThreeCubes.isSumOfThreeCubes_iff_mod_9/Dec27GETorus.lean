import Dec27Hermitian
import Dec27TriShort

/-! Normalizing a twisted factor with one complementary cubic norm. -/
namespace ThreeCubesResearch.Dec27GE.Torus
open EisensteinResidual QuadraticAlgebra NormGrid NormGrid.Hermitian ThreeFactors

variable {n x y p k H : ℤ} {W V : Vec ℤ}

/-- This choice of norm and product exists at every nonzero pair divisor. -/
theorem supply (hn : ReciprocalPlane.Noncube n) (hp : p ≠ 0) (h : p ∣ n-x^3) :
    ∃ k W V, Allowed n k ∧ Small n p W ∧ N n W=k*p ∧
      mul n V W = sc k (thetaSub x) := by
  obtain ⟨k,W,hk,hw,dv,nw⟩ := short hn hp h
  obtain ⟨V,hv⟩ := divides_adjoint h dv
  refine ⟨k,W,V,hk,hw,nw,?_⟩
  apply sc_inj hp
  rw [← mul_sc,← hv,adj_cancel,nw]
  apply Vec.ext <;> simp only [sc] <;> ring

/-- The element σ(W♯)−ω²σ(V) in the cubic extension of the Eisenstein order. -/
def twist (n : ℤ) (W V : Vec ℤ) : Vec Eis :=
  let D := adj n W
  ⟨pair (D.r+V.r) V.r,pair (-V.s) D.s,pair (-D.t) (-D.t-V.t)⟩

def sheet (p x : ℤ) := pair (p-x) (-x)

def charge (p x H : ℤ) := pair (p^2-H-3*p*x) (3*x^2-3*p*x)

theorem multiply (n : ℤ) (W V : Vec ℤ) :
    mul (n:Eis) (twist n W V) (rot W) =
      let T := mul n V W
      ⟨pair (N n W + T.r) T.r, pair (-T.s) 0, pair 0 (-T.t)⟩ := by
  apply Vec.ext <;> apply QuadraticAlgebra.ext <;>
    simp only [twist,rot,pair,adj,mul,N,re_mul,im_mul,re_add,im_add,
      re_intCast,im_intCast,Int.cast_id] <;> ring

theorem shape (nw : N n W=k*p) (vw : mul n V W = sc k (thetaSub x)) :
    mul (n:Eis) (twist n W V) (rot W) = sc (-(k:Eis)) (thetaSub (sheet p x)) := by
  rw [multiply,nw,vw]
  apply Vec.ext <;> apply QuadraticAlgebra.ext <;>
    simp only [sheet,thetaSub,pair,sc,re_mul,im_mul,re_neg,im_neg,re_one,im_one,
      re_zero,im_zero,re_intCast,im_intCast,Int.cast_id] <;> ring

theorem charge_eq (h : n=x^3+p*H) :
    sheet p x ^ 3 - (n:Eis) = (p:Eis) * charge p x H := by
  apply QuadraticAlgebra.ext <;>
    simp only [sheet,charge,pair,h,pow_succ,pow_zero,re_mul,im_mul,re_one,im_one,
      re_sub,im_sub,re_intCast,im_intCast,Int.cast_id] <;> ring

theorem cubic_norm (hp : p ≠ 0) (hk : k ≠ 0) (h : n=x^3+p*H)
    (nw : N n W=k*p) (vw : mul n V W = sc k (thetaSub x)) :
    N (n:Eis) (twist n W V) = (k:Eis)^2 * charge p x H := by
  have e := congrArg (N (n:Eis)) (shape nw vw)
  rw [NormGrid.norm_mul,N_rot,nw,Int.cast_mul,norm_sc,norm_theta,
    ← neg_sub (sheet p x ^ 3),charge_eq h] at e
  apply mul_right_cancel₀ (show (k:Eis)*p ≠ 0 by exact_mod_cast mul_ne_zero hk hp)
  rw [e]
  ring

def gap (p H y : ℤ) := p^2-H-3*p*y+3*y^2

theorem split (p x H y : ℤ) :
    charge p x H = 3 * sheet y x * sheet (p-y) x + (gap p H y:Eis) := by
  apply QuadraticAlgebra.ext <;>
    simp only [charge,sheet,pair,gap,re_mul,im_mul,re_add,im_add,
      re_ofNat,im_ofNat,re_intCast,im_intCast,Int.cast_id] <;> ring

theorem norm_dvd_integer {d r : ℤ} (cop : IsCoprime x y)
    (h : (d:Eis) * sheet y x ∣ (r:Eis)) :
    d * (x^2-x*y+y^2) ∣ r := by
  obtain ⟨M,hM⟩ := h
  have hr := congrArg QuadraticAlgebra.re hM
  have hi := congrArg QuadraticAlgebra.im hM
  simp only [sheet,pair,re_intCast,im_intCast,re_mul,im_mul,Int.cast_id] at hr hi
  obtain ⟨a,b,eq⟩ := cop
  refine ⟨a*M.im+b*M.re,?_⟩
  linear_combination (a*x+b*y)*hr+(a*y-(a+b)*x)*hi-r*eq

theorem recover {c : ℤ} (hc : c ∣ 3)
    (hp : p ≠ 0) (hk : k ≠ 0) (h : n=x^3+p*H)
    (nw : N n W=k*p) (vw : mul n V W = sc k (thetaSub x))
    (cop : IsCoprime x y)
    (factor : (k:Eis)^2 * ((c:Eis)*sheet y x) ∣ N (n:Eis) (twist n W V))
    (small : |gap p H y| < c*(x^2-x*y+y^2)) :
    x^3 + y^3 + (p-y)^3 = n := by
  rw [cubic_norm hp hk h nw vw] at factor
  have dv : (c:Eis)*sheet y x ∣ charge p x H := by
    obtain ⟨D,hd⟩ := factor
    refine ⟨D,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 (show (k:Eis) ≠ 0 by exact_mod_cast hk))
    rw [hd,mul_assoc]
  have ds : (c:Eis)*sheet y x ∣ (gap p H y:Eis) := by
    rw [split] at dv
    apply (dvd_add_right _).mp dv
    obtain ⟨b,hb⟩ := hc
    refine ⟨(b:Eis)*sheet (p-y) x,?_⟩
    rw [show (3:Eis) = c*(b:Eis) by exact_mod_cast hb]
    ring
  have ez := Int.eq_zero_of_abs_lt_dvd (norm_dvd_integer cop ds) small
  unfold gap at ez
  linear_combination p*ez-h

#print axioms supply
#print axioms cubic_norm
#print axioms recover
end ThreeCubesResearch.Dec27GE.Torus
