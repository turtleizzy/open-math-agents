import Dec26GUConePatch

/-! A finite seed controls the two exact trace conditions at a fixed level. -/
namespace ThreeCubesResearch.GUCone

variable {m : ℕ} {n q w z r v : ℤ}

private theorem at_three (x : ZMod 3) :
    (1^3+x)^2=1 ∨ ((-1)^3+x)^2=1 := by revert x;decide

private theorem choose_sign (n : ℤ) :
    ∃ s : ℤ, s^2=1 ∧ ((s:ZMod 3)^3+((n+3:ℤ):ZMod 3))^2=1 := by
  rcases at_three ((n+3:ℤ):ZMod 3) with h|h
  · exact ⟨1,by decide,by simpa only [Int.cast_one] using h⟩
  exact ⟨-1,by decide,by simpa only [Int.cast_neg,Int.cast_one] using h⟩

theorem choose_z (hq : q=w^3+n+3) (cp : IsCoprime q (n+3)) (cq : (q:ZMod 3)=1)
    (hp : IsUnit ((q*(3*((n+3)^2-q^3)):ℤ):ZMod m)) (Z : ZMod m) :
    ∃ z r v : ℤ, (z:ZMod m)=Z ∧ Row n q z r v ∧ IsCoprime ((n+3)^2-q^3) z := by
  let L := (n+3)^2-q^3
  have cl : IsCoprime q L := by
    rw [show L=(n+3)^2+(-q^2)*q by unfold L;ring]
    exact (show IsCoprime q ((n+3)^2) from cp.pow_right).add_mul_right_right _
  have c₃ : IsCoprime q 3 := (cast_coprime (m:=3) (x:=q) (by rw [cq];exact isUnit_one)).symm
  obtain ⟨a,b,e⟩ := c₃.mul_right cl
  obtain ⟨s,hs,h₃⟩ := choose_sign n
  obtain ⟨z,hz,k,hk⟩ := patch hp (w+q*a*(s-w)) Z
  change z-(w+q*a*(s-w))=q*(3*L)*k at hk
  have dz : z-s=3*L*(q*k-b*(s-w)) := by linear_combination hk+(s-w)*e
  have cpz : IsCoprime L z :=
    ⟨-3*(q*k-b*(s-w))*s,s,by linear_combination s*dz+hs⟩
  have es : (z:ZMod 3)=(s:ZMod 3) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    exact ⟨-L*(q*k-b*(s-w)),by push_cast;linear_combination -dz⟩
  have dw : q∣z-w := ⟨a*(s-w)+3*L*k,by linear_combination hk⟩
  obtain ⟨j,hj⟩ : q∣z^3-w^3 := by
    rw [show z^3-w^3=(z-w)*(z^2+z*w+w^2) by ring]
    exact dvd_mul_of_dvd_left dw _
  let r := 1+j
  have er : q*r=z^3+n+3 := by unfold r;linear_combination hq-hj
  have vr : (r:ZMod 3)^2=1 := by
    have ec : (q:ZMod 3)*r=(z:ZMod 3)^3+((n+3:ℤ):ZMod 3) := by
      rw [←Int.cast_mul,er,add_assoc,Int.cast_add,Int.cast_pow]
    rw [cq,one_mul,es] at ec
    rw [ec,h₃]
  have dv : (3:ℤ)∣r^2+3*r*z-q := by
    change ((3:ℕ):ℤ)∣_
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [vr,cq,show (3:ZMod 3)=0 by decide]
    ring
  obtain ⟨v,hv⟩ := dv
  exact ⟨z,r,v,hz,⟨er,hv.symm⟩,cpz⟩

theorem global (hm : 1<m) (o : Seed (n:ZMod m)) : Partial n m := by
  obtain ⟨W,Q,Z,R,V,eQ,h,h₃,hN,hQ,hL,hH,hg⟩ := o
  obtain ⟨q,w,hw,hq,cp,cq⟩ := choose_q hN h₃ W
  have eq : (q:ZMod m)=Q := by rw [hq,eQ];push_cast;rw [hw]
  have hp : IsUnit ((q*(3*((n+3)^2-q^3)):ℤ):ZMod m) := by
    push_cast
    rw [eq]
    exact hQ.mul (h₃.mul hL)
  obtain ⟨z,r,v,hz,k,hc⟩ := choose_z hq cp cq hp Z
  have er : (r:ZMod m)=R := by
    apply hQ.mul_right_inj.mp
    rw [←eq,←Int.cast_mul,k.first,eq,h.first]
    push_cast
    rw [hz]
  have ev : (v:ZMod m)=V := by
    apply h₃.mul_right_inj.mp
    rw [h.second,←Int.cast_ofNat (R:=ZMod m) (n:=3),←Int.cast_mul,k.second]
    push_cast
    rw [er,hz,eq]
  have en : ((Norm (z+r) z v:ℤ):ZMod m)=Norm (Z+R) Z V := by
    unfold Norm
    push_cast
    rw [ev,hz,er]
  have cH : IsCoprime (m:ℤ) (Norm (z+r) z v) := cast_coprime (by rw [en];exact hH)
  have hn : Norm (z+r) z v≠0 := by
    intro e
    have hu := cH.isUnit_of_dvd (e ▸ dvd_zero _)
    rw [Int.isUnit_iff] at hu
    omega
  apply k.matrix (k.coprime hc) hn cH _ (by omega)
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_add,en,Int.cast_add,hz,er,hg]

#print axioms choose_z
#print axioms global
end ThreeCubesResearch.GUCone
