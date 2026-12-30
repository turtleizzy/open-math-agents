import Dec30NXTBoundScale

/-! Every fixed negative conic admits a uniform multiplicative step at any prescribed congruence. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric

variable {n u v M : ℤ}

theorem bounded_orbit (hn : n≠0) (hu : u<0) (hv : 0<v) (hm : M≠0) :
    ∃ K : ℤ, 0<K ∧ ∀ {a b c d : ℤ}, Mixed n a b c d → v*d=u*c →
      ∃ A B C D : ℤ, Mixed n A B C D ∧ v*D=u*C ∧
      M ∣ A-a ∧ M ∣ B-b ∧ M ∣ C-c ∧ M ∣ D-d ∧ |c| < |C| ∧ |C| ≤ K * |c| := by
  let N := n*M
  let m := 2*ell u v*v*N
  have hl := ell_ne u v hu hv
  have dp : 0<discr u v := mul_pos hv hl
  have mp : m≠0 := by unfold m N;positivity
  have nn : 4*v^3*u^3*n^2<0 := by
    have un := neg_pos.mpr hu
    linarith only [show 0<4*v^3*(-u)^3*n^2 by positivity]
  obtain ⟨K,hk,jump⟩ := bounded_jump hu.ne hv.ne' rfl dp nn mp
    (show (0:ℤ)≤2*|v^3*n| by positivity)
  refine ⟨K*(ell u v+|v^3*n|+1)+|v^3*n|,by positivity,?_⟩
  intro a b c d p hr
  obtain ⟨Z,W,normeq,⟨x,hx⟩,⟨y,hy⟩,high,bound⟩ := jump _ _ (p.row.norm p.dn hr)
  let A := a+N*(ell u v*y-v*x)
  let B := b-N*(ell u v*y+v*x)
  let C := c+2*v*N*x
  let D := d+2*u*N*x
  have xeq : X n u v C=Z := by
    unfold X C
    unfold X m at hx
    linear_combination -hx
  have yeq : Y v A B=W := by
    unfold Y A B
    unfold Y m at hy
    linear_combination -hy
  rw [←xeq] at high bound
  obtain ⟨big,lim⟩ := size_control hl hk (p.row.nz p.dn).2.2 high bound
  have cn : C≠0 := abs_pos.mp ((abs_nonneg _).trans_lt big)
  have r : v*D=u*C := by unfold D C;linear_combination hr
  have dn : D≠0 := by
    intro e
    rw [e,mul_zero] at r
    exact mul_ne_zero hu.ne cn r.symm
  have e : A+B+C=n := by unfold A B C;linear_combination p.row.level
  have row : Row n A B C D := by
    refine reverse hv.ne' hl.ne' r e ?_
    rw [xeq,yeq,normeq]
  have qa : N ∣ A-a := ⟨ell u v*y-v*x,by unfold A;ring⟩
  have qb : N ∣ B-b := ⟨-(ell u v*y+v*x),by unfold B;ring⟩
  have qc : N ∣ C-c := ⟨2*v*x,by unfold C;ring⟩
  have qd : N ∣ D-d := ⟨2*u*x,by unfold D;ring⟩
  have nn : n ∣ N := dvd_mul_right _ _
  have mm : M ∣ N := dvd_mul_left _ _
  have sg : C*D<0 := by
    apply neg_of_mul_neg_right _ hv.le
    rw [show v*(C*D)=C*(v*D) by ring,r,show C*(u*C)=u*C^2 by ring]
    exact mul_neg_of_neg_of_pos hu (by positivity)
  exact ⟨A,B,C,D,⟨row,p.pr.congr e (nn.trans qa) (nn.trans qb) (nn.trans qc),dn,sg⟩,r,
    mm.trans qa,mm.trans qb,mm.trans qc,mm.trans qd,big,lim⟩


#print axioms bounded_orbit
end Toric

end ThreeCubesResearch.NX
