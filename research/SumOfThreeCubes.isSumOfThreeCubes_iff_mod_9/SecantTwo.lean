import SecantRepulsion
import SecantsAtTwo

/-! At a target twice an odd number, a primitive rational point whose
denominator is twice an odd number and a point of odd denominator lie on
a transverse secant. The reverse polar is a unit or is four modulo eight. -/
namespace ThreeCubesResearch.SecantTwo

open CubeDescentFamily SecantRepulsion

private def red : ZMod 8 →+* ZMod 2 := ZMod.castHom (by decide : 2∣8) _

private theorem infinity_shape : ∀ a b c : ZMod 8, a^3+b^3+c^3=0 →
    (4*a≠0 ∨ 4*b≠0 ∨ 4*c≠0) →
    (red a=0 ∧ red b=1 ∧ red c=1 ∧ b+c=0) ∨
    (red b=0 ∧ red c=1 ∧ red a=1 ∧ c+a=0) ∨
    (red c=0 ∧ red a=1 ∧ red b=1 ∧ a+b=0) := by decide +kernel

private theorem affine_shape : ∀ x y z : ZMod 8, 2*(x^3+y^3+z^3)=4 →
    (red x=0 ∧ red y=1 ∧ red z=1) ∨ (red y=0 ∧ red z=1 ∧ red x=1) ∨
    (red z=0 ∧ red x=1 ∧ red y=1) := by decide +kernel

private theorem first_even (a b c x y z : ZMod 8)
    (ha : red a=0) (hb : red b=1) (hc : red c=1) (eq : b+c=0)
    (hq : 2*(x^3+y^3+z^3)=4) :
    4*(a*x^2+b*y^2+c*z^2)≠0 ∨ a*x^2+b*y^2+c*z^2=0 := by
  have square : ∀ t : ZMod 8, red t=1 → t^2=1 := by decide +kernel
  have even : ∀ s t : ZMod 8, red s=0 → red t=0 → s*t^2=0 := by decide +kernel
  have unit : ∀ t : ZMod 8, red t=1 → 4*t≠0 := by decide +kernel
  rcases affine_shape x y z hq with ⟨hx,hy,hz⟩ | ⟨hy,hz,hx⟩ | ⟨hz,hx,hy⟩
  · right; simpa [even a x ha hx,square y hy,square z hz] using eq
  · left; apply unit; simp [ha,hb,hc,hx,hy,hz]
  · left; apply unit; simp [ha,hb,hc,hx,hy,hz]

private theorem table (a b c x y z : ZMod 8) (ha : a^3+b^3+c^3=0)
    (hb : 4*a≠0 ∨ 4*b≠0 ∨ 4*c≠0) (hc : 2*(x^3+y^3+z^3)=4) :
    4*(a*x^2+b*y^2+c*z^2)≠0 ∨ a*x^2+b*y^2+c*z^2=0 := by
  rcases infinity_shape a b c ha hb with ⟨h₁,h₂,h₃,h₄⟩ | ⟨h₁,h₂,h₃,h₄⟩ | ⟨h₁,h₂,h₃,h₄⟩
  · exact first_even a b c x y z h₁ h₂ h₃ h₄ hc
  · simpa only [add_assoc,add_comm,add_left_comm] using
      first_even b c a y z x h₁ h₂ h₃ h₄ (by linear_combination hc)
  · simpa only [add_assoc,add_comm,add_left_comm] using
      first_even c a b z x y h₁ h₂ h₃ h₄ (by linear_combination hc)

private theorem scalar_table : ∀ n d e : ZMod 8, 2*n=4 → 2*d=4 → 4*e≠0 →
    n*d^3=0 ∧ 2*(n*e^3)=4 ∧ n*e^2*d=4 := by decide +kernel

private theorem twice {d : ℤ} (h : d%4=2) : 2*(d:ZMod 8)=4 := by
  have eqn : d=4*(d/4)+2 := by omega
  conv_lhs => rw [eqn]
  push_cast; ring_nf; simp [show (8:ZMod 8)=0 by decide]

private theorem odd_nonzero {e : ℤ} (h : ¬2∣e) : 4*(e:ZMod 8)≠0 := by
  have eqn : e=2*(e/2)+1 := by omega
  conv_lhs => rw [eqn]
  push_cast; ring_nf; simp [show (8:ZMod 8)=0 by decide]; decide

theorem reverse_unit_or_four {n d e : ℤ} {P Q : Vector}
    (hn : n%4=2) (hd : d%4=2) (he : ¬2∣e)
    (hp : ¬2∣P 0 ∨ ¬2∣P 1 ∨ ¬2∣P 2)
    (hP : total P=n*d^3) (hQ : total Q=n*e^3) :
    ¬2∣mixed n Q P e d ∨ (mixed n Q P e d:ZMod 8)=4 := by
  obtain ⟨h₁,h₂,h₃⟩ := scalar_table n d e (twice hn) (twice hd) (odd_nonzero he)
  have e₁ := congrArg (Int.castRingHom (ZMod 8)) hP
  have e₂ := congrArg (Int.castRingHom (ZMod 8)) hQ
  simp only [total,map_add,map_pow,map_mul,Int.coe_castRingHom] at e₁ e₂
  have test := table (P 0) (P 1) (P 2) (Q 0) (Q 1) (Q 2) (e₁.trans h₁)
    (hp.imp odd_nonzero (Or.imp odd_nonzero odd_nonzero)) (by rw [e₂,h₂])
  have expr : (mixed n Q P e d:ZMod 8)=
      (P 0:ZMod 8)*(Q 0:ZMod 8)^2+(P 1:ZMod 8)*(Q 1:ZMod 8)^2+
      (P 2:ZMod 8)*(Q 2:ZMod 8)^2-4 := by
    unfold mixed polar; push_cast; rw [h₃]; ring
  rcases test with unit | zero
  · left
    rintro ⟨k,hk⟩
    have e := congrArg (Int.castRingHom (ZMod 8)) hk
    simp only [Int.coe_castRingHom,map_mul,map_ofNat] at e
    rw [expr] at e
    apply unit
    calc
      _ = (k:ZMod 8)*8+16 := by linear_combination 4*e
      _ = 0 := by simp [show (8:ZMod 8)=0 by decide,show (16:ZMod 8)=0 by decide]
  · right; rw [expr,zero]; decide

theorem transverse {n d e : ℤ} {P Q : Vector}
    (hn : n%4=2) (hd : d%4=2) (he : ¬2∣e)
    (hp : ¬2∣P 0 ∨ ¬2∣P 1 ∨ ¬2∣P 2)
    (hP : total P=n*d^3) (hQ : total Q=n*e^3) :
    mixed n P Q d e≠0 ∧ mixed n Q P e d≠0 := by
  let p : CubicPath.Point ℤ := ![P 0,P 1,P 2,d]
  let q : CubicPath.Point ℤ := ![Q 0,Q 1,Q 2,e]
  have ep : CubicPath.On n p := hP
  have eq : CubicPath.On n q := hQ
  have fd := SecantsAtTwo.four_not_dvd_polar (n:=n) (P:=p) (Q:=q)
    (by change n%4=2%4; omega) ep eq (show 2∣d by omega) hp he
  have r := reverse_unit_or_four hn hd he hp hP hQ
  refine ⟨fun h => fd ?_,fun h => ?_⟩
  · change 4∣mixed n P Q d e; rw [h]; exact dvd_zero _
  · rw [h] at r
    rcases r with r | r
    · exact r (dvd_zero _)
    · exact (by decide : (0:ZMod 8)≠4) (by simpa only [Int.cast_zero] using r)

/-- An integral point for a target twice an odd integer is equivalent to an
odd-denominator point for which the reverse polar ratio is an integer and
a single divisor divides all three coordinate differences. The forward
construction uses a fixed primitive point of denominator two. -/
theorem integer_iff {n : ℤ} (hn : n%4=2) (P : Vector) (hP : total P=n*2^3)
    (hp : ¬2∣P 0 ∨ ¬2∣P 1 ∨ ¬2∣P 2) :
    SumOfThreeCubes.IsSumOfThreeCubes n ↔
      ∃ (Q : Vector) (e b : ℤ), ¬2∣e ∧ total Q=n*e^3 ∧ mixed n P Q 2 e≠0 ∧
        mixed n Q P e 2=b*mixed n P Q 2 e ∧ 2*b-e≠0 ∧
        ∀ j, 2*b-e ∣ difference P Q 2 e j := by
  constructor
  · rintro ⟨x,y,z,hxyz⟩
    let R : Vector := ![x,y,z]
    have hR : total R=n*(1:ℤ)^3 := by simpa [R,total] using hxyz.symm
    let A := mixed n P R 2 1
    let B := mixed n R P 1 2
    obtain ⟨hA,hB⟩ := transverse hn (by norm_num : (2:ℤ)%4=2) (by decide : ¬(2:ℤ)∣1) hp hP hR
    let g : ℤ := Int.gcd A B
    let a := A/g
    let b := B/g
    have ha : A=g*a := by rw [mul_comm]; exact (Int.ediv_mul_cancel (Int.gcd_dvd_left A B)).symm
    have hb : B=g*b := by rw [mul_comm]; exact (Int.ediv_mul_cancel (Int.gcd_dvd_right A B)).symm
    have ha0 : a≠0 := fun e => hA (by simpa [e] using ha)
    have hb0 : b≠0 := fun e => hB (by simpa [e] using hb)
    have hab : IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.2
      (Int.gcd_ediv_gcd_ediv_gcd_of_ne_zero_left (show A≠0 from hA))
    let Q : Vector := fun j => b*P j-a*R j
    let e := b*2-a
    have hQ : total Q=n*e^3 := by simpa [Q,e] using third_point hP hR ha hb
    let p : CubicPath.Point ℤ := ![P 0,P 1,P 2,2]
    let r : CubicPath.Point ℤ := ![R 0,R 1,R 2,1]
    have hp₄ : CubicPath.On n p := hP
    have hr₄ : CubicPath.On n r := hR
    have hline : CubicPath.On n (fun i => b*p i+(-a)*r i) := by
      change (b*P 0+-a*R 0)^3+(b*P 1+-a*R 1)^3+(b*P 2+-a*R 2)^3=n*(b*2+-a*1)^3
      dsimp [Q,e,total] at hQ; linear_combination hQ
    have he : ¬2∣e := by
      have ht := SecantsAtTwo.third_on_line (P:=p) (Q:=r) (s:=b) (t:=-a)
        (by change n%4=2%4; omega) hp₄ hr₄ (dvd_refl 2) hp (by decide : ¬(2:ℤ)∣1)
        hb0 (neg_ne_zero.mpr ha0) hab.symm.neg_right hline
      change ¬2∣b*2+(-a)*1 at ht
      simpa [e,sub_eq_add_neg] using ht
    have ep : mixed n P Q 2 e= -a*A := by
      dsimp [mixed,polar,Q,e,A]; unfold total at hP
      linear_combination b*hP
    have back : mixed n Q P e 2=b*mixed n P Q 2 e := by
      have relation : a*B=b*A := by rw [ha,hb]; ring
      dsimp [mixed,polar,Q,e,A,B] at relation ⊢
      unfold total at hP
      linear_combination a*relation
    have diff : 2*b-e=a := by dsimp [e]; ring
    refine ⟨Q,e,b,he,hQ,ep.trans_ne (mul_ne_zero (neg_ne_zero.mpr ha0) hA),back,
      diff.trans_ne ha0,?_⟩
    intro j
    rw [diff]; refine ⟨2*R j-P j,?_⟩
    dsimp [difference,Q,e]; ring
  · rintro ⟨Q,e,b,he,hQ,_,back,hs,hdiv⟩
    have hde := (show Prime (2:ℤ) by norm_num).coprime_iff_not_dvd.2 he
    have eqn : b*2-1*e=2*b-e := by ring
    obtain ⟨R,hR,_⟩ := (integral_criterion (P:=P) (Q:=Q) (a:=1) (b:=b)
      (g:=mixed n P Q 2 e) hde isCoprime_one_left (eqn.trans_ne hs) hP hQ
      (by ring) (back.trans (mul_comm _ _))).2 (fun j => eqn.symm ▸ hdiv j)
    exact ⟨R 0,R 1,R 2,hR.symm⟩

def center114 : Vector := ![55956937,-14232281,-55648340]

theorem at_114 : SumOfThreeCubes.IsSumOfThreeCubes (114:ℤ) ↔
    ∃ (Q : Vector) (e b : ℤ), ¬2∣e ∧ total Q=114*e^3 ∧ mixed 114 center114 Q 2 e≠0 ∧
      mixed 114 Q center114 e 2=b*mixed 114 center114 Q 2 e ∧ 2*b-e≠0 ∧
      ∀ j, 2*b-e ∣ difference center114 Q 2 e j := by
  apply integer_iff (by decide)
  · change (55956937:ℤ)^3+(-14232281)^3+(-55648340)^3=114*2^3; norm_num
  · exact Or.inl (by decide : ¬(2:ℤ)∣55956937)

end ThreeCubesResearch.SecantTwo
