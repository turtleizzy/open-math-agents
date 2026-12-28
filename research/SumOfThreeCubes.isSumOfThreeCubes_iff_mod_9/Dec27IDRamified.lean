import Dec27IDTranslated

/-! An Eisenstein pair using the ramified prime and a nontrivial unit. -/

namespace ThreeCubesResearch.IDRamified

open EisensteinResidual QuadraticAlgebra IDTranslated

def rot : Eis := ⟨0,1⟩

variable {M L S D n x y p k u v : ℤ} {A B β W X : Eis}

theorem to_plane (hm : A.norm=M) (hw : W=B^3*(star A*β))
    (hx : X=rot*A^2*β) (hu : ((B*star A)^3).re=u) (hv : ((B*star A)^3).im=v) :
    M^2*W.re=(v-u)*X.re+u*X.im ∧ M^2*W.im= -u*X.re+v*X.im := by
  have h : algebraMap ℤ Eis (M^2)*W=(B*star A)^3*(star rot*X) := by
    have hrot : star rot*rot=1 := by ext <;> norm_num [rot,re_mul,im_mul]
    rw [hw,hx,← hm,map_pow,algebraMap_norm_eq_mul_star]
    linear_combination -(B*star A)^3*A^2*β*hrot
  generalize M^2 = d at *
  have hr := congrArg QuadraticAlgebra.re h
  have hi := congrArg QuadraticAlgebra.im h
  simp [rot,re_mul,im_mul,hu,hv] at hr hi
  exact ⟨by linear_combination hr,by linear_combination hi⟩

theorem output (hm : A.norm=M) (hl : B.norm=L) (h0 : L ≠ 0)
    (hw : W=B^3*(star A*β)) (hx : X=rot*A^2*β)
    (hs : 3*S*L=ell W+1) (hd : D=W.re-2*W.im-1)
    (ht : 3*M*ell X=W.im+1) (hn : D^3-27*n*L^3-9*S*D*L=1) :
    S^3+(-X.re)^3+(-X.im)^3=n := by
  have hw' : W.norm = L^3*(M*β.norm) := by
    rw [hw,map_mul,map_pow,map_mul,hl,show (star A).norm=A.norm by simp,hm]
  have hx' : X.norm=M^2*β.norm := by
    have hr : rot.norm=1 := by rw [norm_formula]; norm_num [rot]
    rw [hx,map_mul,map_mul,map_pow,hm,hr,one_mul]
  have eq := IDHesse.split (S:=S) (n:=n) (L:=3*L) (D:=D)
    (by linear_combination hn)
  have hq : (S*(3*L))^2+(D-1)*S*(3*L)+D^2+D+1=3*W.norm := by
    rw [norm_formula,mul_assoc (D-1) S (3*L),hd,show S*(3*L)=W.re+W.im+1 by unfold ell at hs; linear_combination hs]
    ring
  have hc : S*(3*L)-D+1=9*M*ell X := by
    unfold ell at hs
    linear_combination hs - hd - 3*ht
  rw [hq,hc,hw'] at eq
  apply mul_left_cancel₀ (show 27*L^3≠0 by exact mul_ne_zero (by decide) (pow_ne_zero _ h0))
  rw [norm_formula] at hx'
  unfold ell at eq
  linear_combination eq - 27*L^3*(X.re+X.im)*hx'

theorem circulant {N : ℤ} (hn : u^2-u*v+v^2 = N^3) :
    (3+u)^3+(3+v-u)^3+(3-v)^3-3*(3+u)*(3+v-u)*(3-v)=(3*N)^3 := by
  linear_combination 27*hn

#print axioms to_plane
#print axioms output
#print axioms circulant

end ThreeCubesResearch.IDRamified
