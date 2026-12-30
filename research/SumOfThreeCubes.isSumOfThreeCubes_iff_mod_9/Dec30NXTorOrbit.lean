import Dec30NXTorConic

/-! The Pell orbit through every primitive mixed-sign point is unbounded inside each congruence class. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric

variable {n a b c d A B C u v : ℤ}

theorem Primitive.congr (p : Primitive a b c) (h : A+B+C=n)
    (ha : n ∣ A-a) (hb : n ∣ B-b) (hc : n ∣ C-c) :
    Primitive A B C := by
  obtain ⟨i,j,k,q⟩ := p
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  obtain ⟨z,hz⟩ := hc
  let t := i*x+j*y+k*z
  refine ⟨i-t,j-t,k-t,?_⟩
  unfold t
  linear_combination q+i*hx+j*hy+k*hz-(i*x+j*y+k*z)*h

theorem orbit (p : Row n a b c d) (hd : d≠0) (pr : Primitive a b c)
    (hn : n≠0) (hu : u<0) (hv : 0<v) (hr : v*d=u*c)
    {M : ℤ} (hm : M≠0) (H : ℤ) :
    ∃ A B C D : ℤ, Row n A B C D ∧ Primitive A B C ∧ D≠0 ∧ v*D=u*C ∧
      M ∣ A-a ∧ M ∣ B-b ∧ M ∣ C-c ∧ M ∣ D-d ∧ H < |C| := by
  let N := n*M
  let m := 2*ell u v*v*N
  let h := ell u v*|H|+|v^3*n|
  have hl := ell_ne u v hu hv
  have dp : 0<discr u v := mul_pos hv hl
  have mp : m≠0 := by unfold m N;positivity
  have hp : 0≤h := by unfold h;positivity
  obtain ⟨Z,W,normeq,⟨x,hx⟩,⟨y,hy⟩,high⟩ :=
    jump hu.ne hv.ne' rfl dp mp hp (X n u v c) (nonzero_Y p hd hu hv hn hr)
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
  have big : |H| < |C| := by
    rw [←xeq] at high
    have k := abs_sub (ell u v*C) (v^3*n)
    rw [abs_mul,abs_of_pos hl] at k
    apply lt_of_mul_lt_mul_left _ hl.le
    unfold h X at high
    linarith only [k,high]
  have cn : C≠0 := abs_pos.mp ((abs_nonneg _).trans_lt big)
  have r : v*D=u*C := by unfold D C;linear_combination hr
  have dn : D≠0 := by
    intro e
    rw [e,mul_zero] at r
    exact mul_ne_zero hu.ne cn r.symm
  have e : A+B+C=n := by unfold A B C;linear_combination p.level
  have row : Row n A B C D := by
    refine reverse hv.ne' hl.ne' r e ?_
    rw [xeq,yeq,normeq,p.norm hd hr]
  have qa : N ∣ A-a := ⟨ell u v*y-v*x,by unfold A;ring⟩
  have qb : N ∣ B-b := ⟨-(ell u v*y+v*x),by unfold B;ring⟩
  have qc : N ∣ C-c := ⟨2*v*x,by unfold C;ring⟩
  have qd : N ∣ D-d := ⟨2*u*x,by unfold D;ring⟩
  have nn : n ∣ N := dvd_mul_right _ _
  have mm : M ∣ N := dvd_mul_left _ _
  exact ⟨A,B,C,D,row,pr.congr e (nn.trans qa) (nn.trans qb) (nn.trans qc),dn,r,
    mm.trans qa,mm.trans qb,mm.trans qc,mm.trans qd,(le_abs_self H).trans_lt big⟩

#print axioms Primitive.congr
#print axioms orbit
end Toric

end ThreeCubesResearch.NX
