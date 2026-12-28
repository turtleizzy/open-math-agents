import Dec27IDTranslated

/-! Trace cancellation for a displacement of the two Eisenstein parameters. -/

namespace ThreeCubesResearch.IDTranslated

open EisensteinResidual QuadraticAlgebra

def companion (A : Eis) : ℤ := A.re-2*A.im

variable {A B W γ z : Eis} {L m P T : ℤ}

theorem coeff (Z : Eis) : ell (Z*W) = W.re*ell Z+W.im*companion Z := by
  simp [ell,companion,re_mul,im_mul]
  ring

theorem displacement (hL : B.norm = L) (hw : W = B^3*γ)
    (ht : ell (A^3*γ-W) = 3) (hz : z = (A-B)*star B) :
    let G := (algebraMap ℤ Eis L+z)^3 - algebraMap ℤ Eis (L^3)
    W.re*ell G+W.im*companion G=3*L^3 := by
  dsimp only
  rw [← coeff]
  have h1 : algebraMap ℤ Eis L+z=A*star B := by
    rw [hz,← hL,algebraMap_norm_eq_mul_star]
    ring
  have h2 : ((algebraMap ℤ Eis L+z)^3 - algebraMap ℤ Eis (L^3))*W =
      algebraMap ℤ Eis (L^3) * (A^3*γ-W) := by
    rw [h1,hw,← hL,map_pow,algebraMap_norm_eq_mul_star]
    ring
  rw [h2]
  generalize L^3 = d
  simp [ell,re_mul,im_mul] at ht ⊢
  linear_combination d*ht

theorem trace_formula (hP : ell z = P) (hT : z.im = T) :
    let G := (algebraMap ℤ Eis L+z)^3 - algebraMap ℤ Eis (L^3)
    ell G = 3*L^2*P+3*L*(P^2-3*T^2)+P^3-9*P*T^2+9*T^3 ∧
    companion G = 3*L^2*(P-3*T)+3*L*(P^2-6*P*T+6*T^2)+
        P^3-9*P^2*T+18*P*T^2-9*T^3 := by
  subst P T
  constructor <;>
    simp [ell,companion,pow_succ,re_mul,im_mul] <;> ring

theorem z_norm (hL : B.norm = L) (hm : (A-B).norm=m)
    (hz : z = (A-B)*star B) (hp : ell z=P) (ht : z.im=T) :
    P^2-3*P*T+3*T^2=m*L := by
  have h : z.norm=m*L := by
    rw [hz,map_mul,hm,show (star B).norm=B.norm by simp,hL]
  rw [norm_formula] at h
  subst P T
  unfold ell
  linear_combination h

theorem trace_cancel (hz : P^2-3*P*T+3*T^2=m*L) :
    3*L^2*P+3*L*(P^2-3*T^2)+P^3-9*P*T^2+9*T^3 =
    3*L^2*(P-m)+3*L*(2*P^2-(3*P-m)*T)+P^2*(P-3*T) := by
  linear_combination 3*(T-L)*hz

#print axioms displacement
#print axioms trace_formula
#print axioms z_norm
#print axioms trace_cancel

end ThreeCubesResearch.IDTranslated
