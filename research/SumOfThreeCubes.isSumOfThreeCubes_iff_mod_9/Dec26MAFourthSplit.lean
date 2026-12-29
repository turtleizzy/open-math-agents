import Dec26MAFourthCompress
import Dec26MANumeratorTest

/-! Partition the denominator into two coprime parts. The cube of one
divides the linear gap. The cube of the other divides both fourth coordinates. -/
namespace ThreeCubesResearch.ReciprocalPlane.FourthPoint
open Compression CommonNumerator

variable {d a c r p q f w A : ℤ}

theorem coprime_slope (hac : IsCoprime a c) (hp : IsCoprime p q)
    (h : test d r c a p q f w) : IsCoprime q a := by
  have hh : a ∣ theta d r c a-c^6 := by
    let u := U d r 1 a c
    let B := -(c*V r 1 a c)
    refine ⟨u*(a*u+B)-c*r*(B+c^3),?_⟩
    unfold u B theta J V
    ring
  obtain ⟨t,ht⟩ := hh
  have ht' : IsCoprime (theta d r c a) a := by
    obtain ⟨i,j,hij⟩ := (show IsCoprime (c^6) a from hac.symm.pow_left)
    exact ⟨i,j-i*t,by linear_combination i*ht+hij⟩
  exact ht'.of_isCoprime_of_dvd_left (h.divisors hp).2

theorem both_cubes {q L B J t M : ℤ} (hq : q≠0)
    (hc : IsCoprime q M) (hj : q∣J) (hm : M=L*t+B+J)
    (hd : q^3∣L*B) :
    ∃ x y : ℤ, q=x*y ∧ IsCoprime x y ∧ x^3∣L ∧ y^3∣B := by
  obtain ⟨y,k,x,hyk,hL,hq'⟩ := primitive_factor (s:=L) (t:=q) (Or.inr hq)
  have hx : x≠0 := fun hz => hq (by rw [hq',hz,zero_mul])
  have hxq : x∣q := ⟨y,hq'⟩
  have hxb : IsCoprime x B := by
    obtain ⟨i,j,hij⟩ := hc.of_isCoprime_of_dvd_left hxq
    obtain ⟨l,hl⟩ := hxq.trans hj
    refine ⟨i+j*(k*t+l),j,?_⟩
    rw [hm,hL,hl] at hij
    linear_combination hij
  have hxl : x^3∣L :=
    hxb.pow_left.dvd_of_dvd_mul_right ((pow_dvd_pow_of_dvd hxq 3).trans hd)
  have hxk : x∣k := by
    apply Int.dvd_of_mul_dvd_mul_left hx
    rw [←hL,←pow_two]
    exact dvd_trans (pow_dvd_pow x (by decide : 2≤3)) hxl
  have hxy := (hyk.of_isCoprime_of_dvd_right hxk).symm
  have hyl : IsCoprime y L := by rw [hL]; exact hxy.symm.mul_right hyk
  have hyq : y∣q := by rw [hq']; exact dvd_mul_left _ _
  exact ⟨x,y,hq',hxy,hxl,hyl.pow_left.dvd_of_dvd_mul_left
    ((pow_dvd_pow_of_dvd hyq 3).trans hd)⟩

theorem partition (h3 : 3∣a) (hac : IsCoprime a c) (hp : IsCoprime p q)
    (h : test d r c a p q f w) (hwq : IsCoprime w q) (he : A=f+p*H a c d) :
    ∃ x y : ℤ, q=x*y ∧ IsCoprime x y ∧ x^3∣gap A f w ∧ y^3∣pair A f w ∧
      y^3∣X A f w ∧ y^3∣Y A f w := by
  have hq3 := (coprime_slope hac hp h).of_isCoprime_of_dvd_right h3
  have hc : IsCoprime q (3*w^2) := hq3.mul_right hwq.symm.pow_right
  obtain ⟨hj,hd⟩ := branch_divisor h hp he
  have hm : 3*w^2=gap A f w*(2*w+A+f)+pair A f w+J f A := by
    unfold gap pair J
    ring
  obtain ⟨x,y,hq,hxy,hx,hy⟩ := both_cubes h.1 hc
    ((dvd_pow_self q (by decide : 3≠0)).trans hj) hm hd
  exact ⟨x,y,hq,hxy,hx,hy,split_common h hp he
    (pow_dvd_pow_of_dvd (by rw [hq];exact dvd_mul_left _ _) 3) hy⟩

private theorem table : ∀ f A w : ZMod 9,
    (w^3+f^3)^2=4 → w^3+A^3=0 → 3*(w-A-f)≠0 ∧ 3*w≠0 := by
  decide +kernel

theorem gap_unit (hd : (d:ZMod 9)^2=4) (h3 : 3∣a) (hac : IsCoprime a c)
    (hp : IsCoprime p q) (h : test d r c a p q f w) (he : A=f+p*H a c d) :
    ¬3∣gap A f w ∧ 9∣w+A := by
  have hq3 := (coprime_slope hac hp h).of_isCoprime_of_dvd_right h3
  have hc3 := hac.of_isCoprime_of_dvd_left h3
  have hnot : ¬(3:ℤ)∣c*q := fun hb =>
    Int.prime_three.not_isUnit ((hc3.mul_right hq3.symm).isUnit_of_dvd' (dvd_refl 3) hb)
  have map (x : ℤ) : 3*(x:ZMod 9)=0 ↔ 3∣x := by
    rw [show (3:ZMod 9)=((3:ℤ):ZMod 9) by norm_num,←Int.cast_mul,ZMod.intCast_zmod_eq_zero_iff_dvd]
    omega
  have hunit : ((c*q:ℤ):ZMod 9)^6=1 :=
    (show ∀ t : ZMod 9, 3*t≠0 → t^6=1 by decide) _ (fun h => hnot ((map _).mp h))
  have h1 : ((w:ZMod 9)^3+(f:ZMod 9)^3)^2=4 := by
    rw [←Int.cast_pow,←Int.cast_pow,←Int.cast_add,h.2.2.2.1,Int.cast_mul,Int.cast_pow,
      mul_pow,hd,←pow_mul,show 3*2=6 by decide,hunit,mul_one]
  have hg : test d r (1*c) (1*a) p q f w := by simpa using h
  have h2 : w^3+A^3=d^2*(a*q)^3 := by rw [he]; simpa using (match_data hg).2.1
  have h27 : (27:ℤ)∣w^3+A^3 := by
    obtain ⟨i,hi⟩ := h3
    rw [h2,hi]
    exact ⟨d^2*(i*q)^3,by ring⟩
  have h9 := dvd_trans (by decide : (9:ℤ) ∣ 27) h27
  have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (w^3+A^3) 9).mpr h9
  push_cast at h0
  obtain ⟨hL,hR⟩ := table _ _ _ h1 h0
  refine ⟨fun hc => hL ?_,?_⟩
  · simpa only [gap,Int.cast_sub] using (map _).mpr hc
  have tb : ∀ w A : ZMod 27, 9*w≠0 → w^3+A^3=0 → 3*(w+A)=0 := by decide +kernel
  have hn : (9:ZMod 27)*(w:ZMod 27)≠0 := by
    rw [show (9:ZMod 27)=((9:ℤ):ZMod 27) by norm_num,←Int.cast_mul]
    intro bad
    have hbad := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 27).mp bad
    apply hR
    apply (map _).mpr
    omega
  have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 27).mpr h27
  push_cast at h'
  have ht := tb _ _ hn h'
  rw [←Int.cast_add,show (3:ZMod 27)=((3:ℤ):ZMod 27) by norm_num,
    ←Int.cast_mul,ZMod.intCast_zmod_eq_zero_iff_dvd] at ht
  omega

#print axioms coprime_slope
#print axioms both_cubes
#print axioms partition
#print axioms gap_unit
end ThreeCubesResearch.ReciprocalPlane.FourthPoint
