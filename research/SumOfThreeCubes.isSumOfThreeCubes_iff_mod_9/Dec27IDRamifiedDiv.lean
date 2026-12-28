import Dec27IDRamified

/-! Linear divisibilities at the two norms of a ramified pair. -/

namespace ThreeCubesResearch.IDRamified

open EisensteinResidual QuadraticAlgebra IDTranslated

variable {M L S D n p k : ℤ} {A B β W : Eis}

theorem residue (hD : D^3-27*n*L^3-9*S*D*L=1)
    (hm : M ∣ D^2-D+1) (hu : M ∣ 3*S*L-D+1) : M ∣ 27*n*L^3-1 := by
  obtain ⟨r,hr⟩ := hm
  obtain ⟨w,hw⟩ := hu
  exact ⟨(D-2)*r-3*D*w,by linear_combination (D-2)*hr - 3*D*hw - hD⟩

theorem norms (hm : A.norm=M) (hl : B.norm=L) (hw : W=B^3*(star A*β))
    (hs : 3*S*L=ell W+1) (hd : D=W.re-2*W.im-1)
    (ht : M ∣ W.im+1) (hn : D^3-27*n*L^3-9*S*D*L=1) :
    M ∣ D^2-D+1 ∧ M ∣ 27*n*L^3-1 := by
  have hw' : W.norm = L^3*(M*β.norm) := by
    rw [hw,map_mul,map_pow,map_mul,hl,show (star A).norm=A.norm by simp,hm]
  rw [norm_formula] at hw'
  obtain ⟨q,hq⟩ := ht
  have h : M ∣ D^2-D+1 := by
    refine ⟨L^3*β.norm+3*q*(W.im-W.re+1),?_⟩
    rw [hd]
    linear_combination hw' + 3*(W.im-W.re+1)*hq
  refine ⟨h,residue hn h ⟨3*q,?_⟩⟩
  unfold ell at hs
  linear_combination hs - hd + 3*hq

theorem linear (hm : A.norm=M) (hl : B.norm=L) (hw : W=B^3*(star A*β))
    (hs : 3*S*L=ell W+1) (hd : D=W.re-2*W.im-1)
    (ht : M ∣ W.im+1) (hp : (B*star A).re=p) (hk : (B*star A).im=k) :
    L ∣ k*D+p ∧ M ∣ k*D+p-k := by
  let C := B^2*β
  have h : star (B*star A)*W = algebraMap ℤ Eis L * (algebraMap ℤ Eis M*C) := by
    rw [hw,← hm,← hl,algebraMap_norm_eq_mul_star,algebraMap_norm_eq_mul_star,
      star_mul,star_star]
    dsimp [C]
    ring
  generalize B * star A = P at hp hk h
  have hr := congrArg QuadraticAlgebra.re h
  have hi := congrArg QuadraticAlgebra.im h
  simp [re_mul,im_mul,hp,hk] at hr hi
  obtain ⟨q,hq⟩ := ht
  unfold ell at hs
  constructor
  · refine ⟨(p-k)*3*S-M*(C.re+C.im),?_⟩
    linear_combination k*hd - (p-k)*hs - hr - hi
  · refine ⟨(p-2*k)*q-L*C.im,?_⟩
    linear_combination k*hd + (p-2*k)*hq - hi

#print axioms residue
#print axioms norms
#print axioms linear

end ThreeCubesResearch.IDRamified
