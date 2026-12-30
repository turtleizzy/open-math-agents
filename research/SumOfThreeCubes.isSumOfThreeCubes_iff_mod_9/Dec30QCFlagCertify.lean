import Dec30QCFlagDigits

/-! All scalar tests hold when the chosen digit avoids the two degeneracies. -/
namespace ThreeCubesResearch.QC

namespace Flag
open EisensteinResidual QuadraticAlgebra

private theorem red_F {a : Eis} (ha : ρ a=0) : (F a:ZMod 3)=0 := by
  have u : (a.re:ZMod 3)=0 := (congrArg re ha).trans re_zero
  have v : (a.im:ZMod 3)=0 := (congrArg im ha).trans im_zero
  rw [F,Int.cast_add,u,v,add_zero]

theorem certifies {q a b c : Eis} {k x y z n : ℤ}
    (ht : Column q a b c x y z) (hd : Digits a b c k)
    (he : x^3+y^3+z^3=n) (hb : q.norm ≤ qBound n)
    (hq : (q.norm:ZMod 3)=1) (hs : ¬3 ∣ y+z)
    (hk : ¬3 ∣ k) (hu : ¬3 ∣ x-k*(y+z)) :
    let d := ofColumn q a b c
    let L := d.T*x-d.A*(y+z)
    Test n d L (y+z) := by
  let d := ofColumn q a b c
  let L := d.T*x-d.A*(y+z)
  have hm : (d.M:ZMod 3)=0 := hd.zero
  have hT : (d.T:ZMod 3)=1 := hd.unit
  have hA : (d.A:ZMod 3)=(k:ZMod 3) := by rw [show d.A=_ from ht.A_value,hd.lead]
  have hB : (d.B:ZMod 3)= -(k:ZMod 3) := by
    change (((b*star c).re-(b*star c).im:ℤ):ZMod 3)=_
    rw [Int.cast_sub,hd.lead,hd.next]
    ring
  have hL : (L:ZMod 3)=((x-k*(y+z):ℤ):ZMod 3) := by
    unfold L
    push_cast
    rw [hA,hT,one_mul]
  have hp : (d.P:ZMod 3)=1 := by
    unfold Key.P
    push_cast
    rw [hm,hT,show (3:ZMod 3)=0 by decide]
    ring
  have nz : d.T ≠ 0 := by intro h; rw [h,Int.cast_zero] at hT; exact zero_ne_one hT
  have hx : d.T*x=L+d.A*(y+z) := by unfold L; ring
  obtain ⟨hy,hz⟩ := ht.marked_pair
  have hv := ht.scalar
  obtain ⟨h₁,h₂⟩ := Key.constraints nz hv rfl hx hy hz
  have hW : (d.W:ZMod 3)=((y+z:ℤ):ZMod 3) := by
    have h : (F (star d.q*d.a^3):ZMod 3)=0 := red_F (by
      rw [map_mul,show ρ (d.a^3)=0 from hd.cube,mul_zero])
    have e := congrArg (fun v : ℤ => (v:ZMod 3)) h₂
    unfold Key.W
    push_cast at e ⊢
    rw [hp,show (3:ZMod 3)=0 by decide] at e
    rw [h]
    linear_combination -e
  refine ⟨hb,nz3.mp (show (q.norm:ZMod 3) ≠ 0 by rw [hq]; decide),
    nz3.mp (by rw [hT]; decide),?_,nz3.mp ?_,nz3.mp ?_,hs,nz3.mp ?_,nz3.mp ?_,
    h₁,h₂,?_,⟨y,hy⟩⟩
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hm
  · rw [hB]
    exact neg_ne_zero.mpr (nz3.mpr hk)
  · rw [hL]
    exact nz3.mpr hu
  · rw [hp]
    decide
  · rw [hW]
    exact nz3.mpr hs
  · change d.T^3*n=d.level L (y+z)
    rw [d.cubic nz h₁ hy hz rfl,←hx,←he]
    ring

#print axioms certifies

end Flag

end ThreeCubesResearch.QC
