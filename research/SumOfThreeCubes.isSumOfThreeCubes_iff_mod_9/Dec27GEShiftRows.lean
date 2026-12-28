import Dec27GEShiftGrowth

/-! Arbitrarily separated coprime rows with a positive discriminant. -/
namespace ThreeCubesResearch.GURec.State.Shift

def Mark (n u : ℤ) : Prop :=
  n%9≠4 ∧ n%9≠5 ∧ u%3≠0 ∧ (n%3≠0 → u%3=(-n)%3) ∧
  (n%9=3 → u%3=2) ∧ (n%9=6 → u%3=1)

theorem Mark.neg {n u : ℤ} (h : Mark n u) : Mark (-n) (-u) := by
  unfold Mark at *
  omega

private theorem cast_eq {a b : ℤ} : (a:ZMod 3)=b ↔ a%3=b%3 :=
  ZMod.intCast_eq_intCast_iff ..

variable {n H p u : ℤ} {r : State ℤ}

private theorem residue (hn : 1<n) (h4 : n%9≠4) (h5 : n%9≠5) (hh : 0≤H) :
    ∃ (r : State ℤ) (p u : ℤ), Ready n H r ∧ Pair n r.x r.y r.l p u ∧
      Mark n u ∧ (p:ZMod 3)≠0 ∧
      (u:ZMod 3)^3+2*(p:ZMod 3)^3-(n:ZMod 3)=0 := by
  have cz (a : ℤ) : (a:ZMod 3)=0 ↔ a%3=0 := by simpa using (cast_eq (a:=a) (b:=0))
  by_cases h3 : (n:ZMod 3)=0
  · let f : ℤ := if n%9=3 then -1 else 1
    have hf : f=1 ∨ f= -1 := by unfold f; split <;> simp
    obtain ⟨r,h,x,y⟩ := bad hn h3 hf H
    obtain ⟨p,u,q⟩ := h.pair hh
    have a := congrArg (fun z : ℤ => (z:ZMod 3)) q.first
    have b := congrArg (fun z : ℤ => (z:ZMod 3)) q.second
    push_cast at a b
    rw [x,y,h3] at a
    rw [x,h3] at b
    have v : ∀ j k z : ZMod 3, (j=1 ∨ j= -1) →
        -(0^2+(-1)^3)=j*k → 2*k^3-0=(-1)*z →
        z=j ∧ k≠0 ∧ z^3+2*k^3-0=0 := by decide
    have t : (f:ZMod 3)=1 ∨ (f:ZMod 3)= -1 := by rcases hf with hf|hf <;> simp [hf]
    obtain ⟨e,c,d⟩ := v _ _ _ t a b
    have eu := cast_eq.mp e
    have nn := (cz n).mp h3
    refine ⟨r,p,u,h,q,?_,c,by rw [h3]; exact d⟩
    unfold Mark
    unfold f at eu
    split at eu <;> omega
  · obtain ⟨r,h,x,y,l⟩ := good hn h3 H
    obtain ⟨p,u,q⟩ := h.pair hh
    have a := congrArg (fun z : ℤ => (z:ZMod 3)) q.trace
    have b := congrArg (fun z : ℤ => (z:ZMod 3)) q.second
    push_cast at a b
    rw [x,y,l] at a
    rw [x] at b
    have v : ∀ j k z : ZMod 3, j≠0 → 2*j^3*k=0^2-(-1)*(-1) →
        2*k^3-j=(-1)*z → z= -j ∧ k≠0 ∧ z^3+2*k^3-j=0 := by decide
    obtain ⟨e,c,d⟩ := v _ _ _ h3 a b
    rw [←Int.cast_neg] at e
    have eu := cast_eq.mp e
    have nn := (cz n).not.mp h3
    refine ⟨r,p,u,h,q,?_,c,d⟩
    unfold Mark
    omega

private theorem positive (hn : 1<n) (h4 : n%9≠4) (h5 : n%9≠5) (hh : n^2≤H) :
    ∃ u p Z : ℤ, H< |p| ∧ H*p^2< |u| ∧ u*p<0 ∧ n=u^3+2*p^3-3*u*p*Z ∧
      0<p^2-4*u*(u+p+Z) ∧ IsCoprime u p ∧ u ≡ n [ZMOD 2] ∧ Mark n u := by
  obtain ⟨r,p,u,h,q,mu,nz,c⟩ := residue hn h4 h5 ((sq_nonneg n).trans hh)
  obtain ⟨lo,hi,sg,b,a⟩ := grow hn h hh q
  obtain ⟨k,hk⟩ := q.dvd
  have eq := congrArg (fun z : ℤ => (z:ZMod 3)) hk
  push_cast at eq
  have nu : (u:ZMod 3)≠0 := by
    have t : (u:ZMod 3)=0 ↔ u%3=0 := by simpa using (cast_eq (a:=u) (b:=0))
    exact t.not.mpr mu.2.2.1
  have kk : (k:ZMod 3)=0 := (mul_eq_zero.mp (eq.symm.trans c)).resolve_left (mul_ne_zero nu nz)
  obtain ⟨Z,hZ⟩ : (3:ℤ)∣k := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp kk
  have level : n=u^3+2*p^3-3*u*p*Z := by linear_combination -hk-u*p*hZ
  have parity : u ≡ n [ZMOD 2] := by
    have cop := h.row.first.of_mul_right_right
    rw [h.eb] at cop
    obtain ⟨i,j,e⟩ := cop.of_mul_right_left
    have ij := congrArg (fun z : ℤ => (z:ZMod 2)) e
    have xy := congrArg (fun z : ℤ => (z:ZMod 2)) q.second
    push_cast at ij xy
    have unit : ∀ a b c d t w : ZMod 2, a*b+c*2=1 → 2*d^3-t=b*w → w=t := by decide
    exact (ZMod.intCast_eq_intCast_iff u n 2).mp (unit _ _ _ _ _ _ ij xy)
  exact ⟨u,p,Z,lo,hi,sg,level,delta b a sg level,q.cop,parity,mu⟩

theorem rows (hn : 1< |n|) (h4 : n%9≠4) (h5 : n%9≠5) (H : ℤ) :
    ∃ u p Z : ℤ, H< |p| ∧ H*p^2< |u| ∧ u*p<0 ∧ n=u^3+2*p^3-3*u*p*Z ∧
      0<p^2-4*u*(u+p+Z) ∧ IsCoprime u p ∧ u ≡ n [ZMOD 2] ∧ Mark n u := by
  have hv : H ≤ max H (n^2) := le_max_left _ _
  rcases lt_or_ge n 0 with h|h
  · rw [abs_of_neg h] at hn
    obtain ⟨u,p,Z,lo,hi,sg,level,d,cp,pa,m⟩ := positive hn (by omega) (by omega)
      (show (-n)^2 ≤ max H (n^2) by rw [neg_sq];exact le_max_right _ _)
    refine ⟨-u,-p,-Z,by rw [abs_neg];omega,?_,by simpa using sg,?_,?_,cp.neg_left.neg_right,?_,?_⟩
    · rw [neg_sq,abs_neg]
      exact (mul_le_mul_of_nonneg_right hv (sq_nonneg p)).trans_lt hi
    · linear_combination -level
    · linarith only [d]
    · simpa using pa.neg
    · simpa using m.neg
  · rw [abs_of_nonneg h] at hn
    obtain ⟨u,p,Z,lo,hi,aux⟩ := positive hn h4 h5
      (show n^2 ≤ max H (n^2) from le_max_right _ _)
    exact ⟨u,p,Z,hv.trans_lt lo,(mul_le_mul_of_nonneg_right hv (sq_nonneg p)).trans_lt hi,aux⟩

#print axioms rows
end ThreeCubesResearch.GURec.State.Shift
