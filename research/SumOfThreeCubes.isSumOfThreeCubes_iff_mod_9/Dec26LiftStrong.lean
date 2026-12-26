import Dec26LiftGlobal
import Dec26LiftPivot
import Dec26LiftPerturb

/-! Effective strong approximation for the two coefficient equations.
The extra precision also covers singular residues and the primes 2 and 3. -/
namespace ThreeCubesResearch.NormLift

variable {n m a b c d u v : ℤ}

theorem lift (hn : n≠0) (hm : m≠0)
    (h : row n u v a b c d ≡ 1 [ZMOD (24*n*m)^2])
    (h' : tail u v a b c d ≡ 0 [ZMOD (24*n*m)^2]) :
    ∃ U V A B C D : ℤ, A*D-B*C≠0 ∧ row n U V A B C D=1 ∧ tail U V A B C D=0 ∧
      u ≡ U [ZMOD m] ∧ v ≡ V [ZMOD m] ∧ a ≡ A [ZMOD m] ∧ b ≡ B [ZMOD m] ∧
      c ≡ C [ZMOD m] ∧ d ≡ D [ZMOD m] := by
  let T := 6*n*m
  have hT : T≠0 := mul_ne_zero (mul_ne_zero (by decide) hn) hm
  have mt : m ∣ T := dvd_mul_left _ _
  have mt' : 3*m ∣ T := ⟨2*n,by dsimp [T];ring⟩
  rw [show 24*n*m=4*T by dsimp [T];ring] at h h'
  obtain ⟨k,t,hk,ht⟩ := pivot (a*d-b*c) T hT
  obtain ⟨r,s,x,y,z,w,H,hd,h1,h2,hu,hv,ha,hb,hc,hh⟩ := perturb h h' t
  obtain ⟨j,hj,cp⟩ := ht _ _ hd
  have h2j := cp.of_isCoprime_of_dvd_right (show 2 ∣ T from ⟨3*n*m,by dsimp [T];ring⟩)
  have h16 : IsCoprime j 16 := by
    rw [show (16:ℤ)=2^4 by decide]
    exact h2j.pow_right
  have hck := (h16.mul_right cp).of_isCoprime_of_dvd_right hk
  have hcp := (cp.of_isCoprime_of_dvd_right mt').mul_right hck
  have hcn := cp.of_isCoprime_of_dvd_right (show 6*n ∣ T from dvd_mul_right _ _)
  have hj0 : j≠0 := by
    intro e
    exact Int.prime_two.not_isUnit (h2j.symm.isUnit_of_dvd (by simp [e]))
  have hk0 : k≠0 := by
    exact ne_zero_of_dvd_ne_zero (mul_ne_zero (by decide) hT) hk
  have hg : x*w-y*z≠0 := hj.symm ▸ mul_ne_zero hk0 hj0
  have dd : 3*m*k ∣ (4*T)^2 := by
    rw [show (4*T)^2=T*(16*T) by ring]
    exact mul_dvd_mul mt' hk
  obtain ⟨U,V,A,B,C,D,e,eq1,eq2,eu,ev,ea,eb,ec,ed⟩ :=
    strong_lift hm hcp hcn hg hj (h1.of_dvd dd) (h2.of_dvd dd)
  exact ⟨U,V,A,B,C,D,ne_of_eq_of_ne e hg,eq1,eq2,(hu.of_dvd mt).trans eu,
    (hv.of_dvd mt).trans ev,(ha.of_dvd mt).trans ea,(hb.of_dvd mt).trans eb,
    (hc.of_dvd mt).trans ec,(hh.of_dvd mt).trans ed⟩

#print axioms lift

end ThreeCubesResearch.NormLift
