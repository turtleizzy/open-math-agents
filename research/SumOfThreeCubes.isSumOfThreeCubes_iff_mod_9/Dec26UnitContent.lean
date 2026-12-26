import Dec26UnitTangent
import Dec26LineNorm

/-! An obstruction controlling the prime divisors of the coefficients
throughout the pencil, and the exact product equation. -/
namespace ThreeCubesResearch.NormDivision
open EisensteinResidual QuadraticAlgebra NormGrid

def obstruction (n u : ℤ) := u^6-20*n*u^3-8*n^2

theorem integral_relation {u n : ℤ} {D B : Eis} (h : polar D B=3*u^2)
    (e : n=u^3+D.norm) :
    4*D.norm*(2*D.norm+3*u^2*move u B)=9*u^2*(wedge D B)^2-obstruction n u := by
  have g := tangent_conic h e
  rw [e] at g ⊢
  unfold obstruction
  linear_combination -3*u^2*g

theorem mixed {D B : Eis} {u : ℤ} (h : polar D B=3*u^2) :
    polar D (out u D B)=2*D.norm+3*u^2*move u B ∧
    wedge D (out u D B)=move u B*wedge D B := by
  rw [←h]
  simp [polar,wedge,out,norm_formula,re_mul,im_mul]
  constructor <;> ring

theorem content {u n : ℤ} {D B : Eis} (h : polar D B=3*u^2)
    (e : n=u^3+D.norm) {p : ℤ} (hp : Prime p) (hn : ¬p∣2*D.norm)
    (hx : p∣(out u D B).re) (hy : p∣(out u D B).im) :
    p∣wedge D B ∧ p∣obstruction n u := by
  have a : p∣2*D.norm+3*u^2*move u B := by
    rw [←(mixed h).1]
    exact dvd_add (dvd_sub (dvd_sub (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_right hy _))
      (dvd_mul_of_dvd_right hx _)) (dvd_mul_of_dvd_right hy _)
  have b : p∣move u B*wedge D B := by
    rw [←(mixed h).2]
    exact dvd_sub (dvd_mul_of_dvd_right hy _) (dvd_mul_of_dvd_right hx _)
  have nt : ¬p∣move u B := fun he => hn ((dvd_add_left (dvd_mul_of_dvd_right he _)).mp a)
  have t := (hp.dvd_mul.mp b).resolve_left nt
  refine ⟨t,?_⟩
  have q := dvd_mul_of_dvd_right a (4*D.norm)
  rw [integral_relation h e] at q
  exact (dvd_sub_right (dvd_mul_of_dvd_right (dvd_pow t (by decide : (2:ℕ)≠0)) _)).mp q

theorem quotient_sum {D B C E L : Eis} {u : ℤ}
    (h : polar D B=3*u^2) (hd : D=E*L) (ha : out u D B=C*L) (hl : L≠0) :
    2*D.norm*(sum C-sum E)=3*move u B*
      (u^2*sum E+(E.re-E.im)*wedge D B) := by
  have eq : (2:Eis)*D.norm*(C-E)=
      (move u B:Eis)*E*((3*u^2:ℤ)+J*(wedge D B:Eis)) := by
    apply mul_right_cancel₀ hl
    rw [←conic_vector h, norm_eis]
    unfold out at ha
    linear_combination -(2*D*star D)*ha + (2*D*star D+2*(move u B:Eis)*B*star D)*hd
  have be := congrArg sum eq
  simp only [sum,re_mul,im_mul,re_add,im_add,re_sub,im_sub,re_intCast,
    im_intCast,Int.cast_id,J] at be ⊢
  norm_num at be
  linear_combination be

/-- The error is a product plus a fixed intercept. In particular
the actual error vanishes exactly at an integral cubic root. -/
theorem sum_iff {D B C E L : Eis} {u s : ℤ}
    (h : polar D B=3*u^2) (hd : D=E*L) (ha : out u D B=C*L)
    (hl : L≠0) (np : D≠0) :
    sum C=s ↔ 2*D.norm*(s-sum E)=3*move u B*
      (u^2*sum E+(E.re-E.im)*wedge D B) := by
  rw [← quotient_sum h hd ha hl]
  constructor
  · rintro rfl; rfl
  · intro eq
    have he := mul_left_cancel₀ (mul_ne_zero (by decide : (2:ℤ)≠0) (norm_pos np).ne') eq
    exact (sub_left_inj.mp he).symm

#print axioms content
#print axioms quotient_sum
#print axioms sum_iff

end ThreeCubesResearch.NormDivision
