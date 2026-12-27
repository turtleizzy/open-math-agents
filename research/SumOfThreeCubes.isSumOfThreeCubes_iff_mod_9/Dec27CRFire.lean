import Dec27CRSeed
import Dec27CRCross

/-! A Pell unit makes the linear term arbitrarily large without
disturbing the prescribed congruences. -/
namespace ThreeCubesResearch.CubicReturn.Line

variable {n M a u r H t k v w : ℤ}

theorem Seed.bpos (o : Seed n M a u r) : 0<B a := by
  have h : 64≤a^6 := by
    calc 64 = (2:ℤ)^6 := by decide
         _ ≤ a^6 := by have := o.ha; gcongr; omega
  unfold B
  omega

theorem Seed.apos (o : Seed n M a u r) : 0<A a := by
  have := o.bpos
  unfold B at this
  unfold A
  omega

theorem Seed.nonsq (o : Seed n M a u r) : ¬IsSquare (3*A a) := by
  rintro ⟨b,hb⟩
  have h : (a:ZMod 5)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr o.five
  have eqn := congrArg (fun x : ℤ => (x:ZMod 5)) hb
  unfold A at eqn
  push_cast at eqn
  rw [h] at eqn
  exact (by decide +kernel : ∀ x : ZMod 5, 3*(4*0^6-1)≠x*x) b eqn

theorem Seed.pell (o : Seed n M a u r) (J : ℤ) :
    ∃ k v : ℤ, J<k ∧ 0<v ∧ (1+A a*k)^2-3*A a*v^2=1 ∧ 20*M∣k ∧ 20*M∣v := by
  have hm := o.hm
  have ap := o.apos
  obtain ⟨x,y,e,B₁,y₁,B₂,⟨i,hi⟩,⟨j,hj⟩⟩ := CubicGapPell.large_solution
    (by positivity) o.nonsq (show 0<A a*(20*M) by positivity) (1+A a*J)
  let k := 20*M*i
  have eqn : x=1+A a*k := by unfold k;linear_combination hi
  rw [eqn] at e B₂
  refine ⟨k,y,?_,y₁,e,⟨i,rfl⟩,⟨A a*j,by linear_combination hj⟩⟩
  exact lt_of_mul_lt_mul_left (by linarith) ap.le

theorem Seed.residue (o : Seed n M a u r) (dk : 20*M∣k) (dv : 20*M∣v)
    (dw : 20*M∣w-r) :
    2∣axis a u k v w-diff a u k v w ∧
    axis a u k v w ≡ u [ZMOD 20*M] ∧ diff a u k v w ≡ 2*a*r-a^3*u [ZMOD 20*M] ∧
    20*M∣(4*w^3-B a*u^2*axis a u k v w)-4*n := by
  obtain ⟨i,hi⟩ := dk
  obtain ⟨j,hj⟩ := dv
  have ds : 20*M∣axis a u k v w-u := by
    refine ⟨i*(A a*u-6*a^4*w)+j*(6*a*w-3*a^3*u),?_⟩
    rw [hi,hj]
    unfold axis c h
    ring
  have dd : 20*M∣diff a u k v w-(2*a*w-a^3*u) := by
    refine ⟨j*Y a u w+i*A a*(2*a*w-a^3*u),?_⟩
    rw [hi,hj]
    unfold diff
    ring
  constructor
  · have d₂ : (2:ℤ)∣20*M := ⟨10*M,by ring⟩
    have ds₂ := d₂.trans ds
    have dd₂ := d₂.trans dd
    have dg : 2∣u+a^3*u := by
      obtain ⟨l,hl⟩ := o.odd
      exact ⟨u+l*(a^2+a+1)*u,by linear_combination (a^2+a+1)*u*hl⟩
    have dh : 2∣2*a*w := ⟨a*w,by ring⟩
    omega
  refine ⟨(Int.modEq_iff_dvd.mpr ds).symm,(Int.modEq_iff_dvd.mpr dd).symm.trans ?_,?_⟩
  · exact (((Int.modEq_iff_dvd.mpr dw).symm.mul_left (2*a)).sub (Int.ModEq.refl _))
  have dw₃ := Int.modEq_iff_dvd.mp ((Int.modEq_iff_dvd.mpr dw).pow 3)
  obtain ⟨b,hb⟩ := dw₃
  obtain ⟨f,hf⟩ := ds
  obtain ⟨z,hz⟩ := o.aim
  exact ⟨z+4*b-B a*u^2*f,by linear_combination hz+4*hb-B a*u^2*hf⟩

theorem Seed.dpos (o : Seed n M a u r) (hw : 0<w) (hk : 0<k) (hv : 0<v)
    (e : (1+A a*k)^2-3*A a*v^2=1) : 0<diff a u k v w := by
  have hc := (coeff_pos o.ha hk hv e).1
  have ha : 0<a := by have := o.ha;omega
  have hu := o.hu
  have ap := o.apos
  have bp := o.bpos
  have big : a^6<A a*B a*v^2 := by
    have h : a^6<A a := by unfold B at bp;unfold A;omega
    nlinarith only [h,mul_le_mul_of_nonneg_left
      (show 1≤B a*v^2 by have := mul_pos bp (pow_pos hv 2);omega) ap.le]
  have eqn : (v*A a)^2-((1+A a*k)*a^3)^2=A a*B a*v^2-a^6 := by
    unfold A B
    unfold A at e
    linear_combination -a^6*e
  have better : 0<v*A a-(1+A a*k)*a^3 := by
    have hi : 0<v*A a := by positivity
    have hj : 0<(1+A a*k)*a^3 := by positivity
    nlinarith only [big,eqn,hi,hj]
  rw [show diff a u k v w=2*a*c a k v*w+(v*A a-(1+A a*k)*a^3)*u by unfold diff Y c;ring]
  positivity

structure Shot (n M a u r H t w s d : ℤ) : Prop where
  large : H≤w
  bottom : B a*u^2≤w
  order : w ≤ s
  parity : 2∣s-d
  dpos : 0<d
  coord : w ≡ r [ZMOD 20*M] ∧ s ≡ u [ZMOD 20*M] ∧ d ≡ 2*a*r-a^3*u [ZMOD 20*M]
  level : 20*M∣(4*w^3-B a*u^2*s)-4*n
  form : q a s d w= -B a*u^2
  bound : |4*w^3-B a*u^2*s|^3≤gain (20*M) (B a*u^2)*s^2
  side : (t= -4*H ∧ 4*w^3-B a*u^2*s< -4*H) ∨ (t=4*H ∧ 4*H≤4*w^3-B a*u^2*s)

theorem Seed.fire (o : Seed n M a u r) (hh : 0<H) (ht : t= -4*H ∨ t=4*H) :
    ∃ w s d, Shot n M a u r H t w s d := by
  let C := B a*u^2
  have hu := o.hu
  have hp := o.hm
  have bp := o.bpos
  have hc : 0<C := by unfold C; positivity
  have hm : 0<20*M := by positivity
  obtain ⟨R,l,b⟩ := raise hm r (C+2*H+20*M)
  have hr : 0<R := by omega
  obtain ⟨k,v,big,hv,e,dk,dv⟩ := o.pell (4*R^3+4*H)
  have hk : 0<k := (show 0<4*R^3+4*H by positivity).trans big
  obtain ⟨c₁,j⟩ := coeff_pos o.ha hk hv e
  have hg := mul_pos c₁ hu
  have hj := hk.trans_le j
  have init : net C (c a k v*u) (h a k v) R< -4*H := by
    have lo : k≤c a k v*u+h a k v*R := by nlinarith
    have up := mul_le_mul_of_nonneg_right (show 1≤C by omega) (show 0≤c a k v*u+h a k v*R by omega)
    unfold net
    linarith
  obtain ⟨w,ww,wd,bd,side⟩ := bracket hm hc hg hj hh (by omega : 2*H≤R)
    (by omega) init ht
  have wr := b.symm.trans (Int.modEq_iff_dvd.mpr wd)
  obtain ⟨p,ss,dd,q₁⟩ := o.residue dk dv (Int.modEq_iff_dvd.mp wr)
  refine ⟨w,axis a u k v w,diff a u k v w,by omega,?_,?_,p,
    o.dpos (by omega) hk hv e,⟨wr.symm,ss,dd⟩,q₁,move o.apos e,bd,side⟩
  · change C≤w
    omega
  unfold axis
  nlinarith

#print axioms Seed.fire
end ThreeCubesResearch.CubicReturn.Line
