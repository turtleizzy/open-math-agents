import Dec27IDTranslatedTrace

/-! An integral auxiliary Eisenstein factor when the difference of the two traces is small. -/

namespace ThreeCubesResearch.IDTranslated

open EisensteinResidual QuadraticAlgebra

def σ : Eis := ⟨-2,-1⟩

def small (R q : ℤ) : Eis := ⟨R-2*q^2,-q^2⟩

variable {m q T R : ℤ} {ρ B z C Z : Eis}

theorem next_factor (hm : ρ.norm=m) (hz : z=ρ*star B)
    (hp : ell z=m+q) (ht : z.im=T) (hr : R=3*q*T-2*m^2-3*q*m) :
    ∃ C : Eis, ρ*C=small R q := by
  let a := algebraMap ℤ Eis q * σ
  let b := algebraMap ℤ Eis (2*m+3*q)
  refine ⟨a*star B-star ρ*(a+b), ?_⟩
  rw [show ρ*(a*star B-star ρ*(a+b))=a*(ρ*star B)-ρ*star ρ*(a+b) by ring,
      ← hz,← algebraMap_norm_eq_mul_star,hm]
  have hx : z.re=m+q-T := by unfold ell at hp; omega
  ext <;> simp [a,b,σ,small,re_mul,im_mul,hx,ht,hr] <;> ring

theorem quotient_norm (hm : ρ.norm=m) (hc : ρ*C=small R q) :
    m*C.norm=R^2-3*q^2*R+3*q^4 := by
  rw [← hm,← map_mul,hc,norm_formula]
  dsimp [small]
  ring

theorem next_trace (hm : ρ.norm=m) (hc : ρ*C=small R q) (hZ : ρ ∣ Z) :
    m ∣ (R-q^2)*(q*Z.re+2*m*Z.im)-q^3*Z.im := by
  obtain ⟨K,hK⟩ := hZ
  have h : Z*star (small R q) = algebraMap ℤ Eis m*(K*star C) := by
    rw [← hc,hK,← hm,algebraMap_norm_eq_mul_star,star_mul]
    ring
  have e : (R-q^2)*Z.re-q^2*Z.im = m*(K*star C).re := by
    have t := congrArg QuadraticAlgebra.re h
    simp [small,re_mul,im_mul] at t ⊢
    linear_combination t
  refine ⟨q*(K*star C).re+2*(R-q^2)*Z.im, ?_⟩
  linear_combination q*e

#print axioms next_factor
#print axioms quotient_norm
#print axioms next_trace

end ThreeCubesResearch.IDTranslated
