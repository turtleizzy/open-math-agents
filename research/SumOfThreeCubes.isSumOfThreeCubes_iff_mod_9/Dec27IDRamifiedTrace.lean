import Dec27IDRamified

/-! The scalar relation on the reciprocal Hesse row and a short Eisenstein coefficient. -/

namespace ThreeCubesResearch.IDRamified

open EisensteinResidual QuadraticAlgebra IDTranslated

variable {M L S D n p k u v : ℤ} {A B β W X : Eis}

theorem trace (hm : A.norm=M) (hl : B.norm=L) (hw : W=B^3*(star A*β))
    (hx : X=rot*A^2*β) (hs : 3*S*L=ell W+1) (hd : D=W.re-2*W.im-1)
    (ht : 3*M*ell X=W.im+1)
    (hu : ((B*star A)^3).re=u) (hv : ((B*star A)^3).im=v) :
    3*S*L*(L^3-9*v)=(L^3+9*u)*D-(L^3+9*(v-u)) := by
  have h : rot*star ((B*star A)^3)*W = algebraMap ℤ Eis (L^3*M)*X := by
    rw [hw,hx,← hm,← hl,map_mul,map_pow,algebraMap_norm_eq_mul_star,
      algebraMap_norm_eq_mul_star,star_pow,star_mul,star_star]
    ring
  have e : (v+u)*W.re+(v-2*u)*W.im=L^3*M*ell X := by
    generalize (B*star A)^3 = P at hu hv h
    generalize L^3*M = d at h ⊢
    have hh := congrArg ell h
    simp [ell,re_mul,im_mul,rot,hu,hv] at hh
    unfold ell
    linear_combination hh
  unfold ell at hs
  linear_combination (L^3-9*v)*hs - (L^3+9*u)*hd - 9*e - 3*L^3*ht

theorem components (hm : A.norm=M) (hl : B.norm=L) (hp : (B*star A).re=p)
    (hk : (B*star A).im=k) :
    p^2-p*k+k^2=M*L ∧
    ((B*star A)^3).re=(p+k)*M*L-3*p*k^2 ∧
    ((B*star A)^3).im=3*k*(M*L-k^2) := by
  have h : (B*star A).norm=M*L := by
    rw [map_mul,hl,show (star A).norm=A.norm by simp,hm,mul_comm]
  rw [norm_formula,hp,hk] at h
  refine ⟨h,?_⟩
  generalize B*star A=P at hp hk ⊢
  constructor
  · simp [pow_succ,re_mul,im_mul,hp,hk]
    linear_combination (p+k)*h
  · simp [pow_succ,re_mul,im_mul,hp,hk]
    linear_combination 3*k*h

#print axioms trace
#print axioms components

end ThreeCubesResearch.IDRamified
