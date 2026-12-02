import RamifiedCancellation
import Mathlib.NumberTheory.FLT.Three

/-! Variable shifts of the third coordinate and a locally soluble fixed pair
sum at 114 with no integral points. -/

namespace ThreeCubesResearch.RamifiedShift114
open RamifiedCancellation

theorem shift_quadric (h u d w x y : ℤ) (hn : d≠0) (sum : x+y= -d)
    (eqn : core u d w=x^3+y^3+(w+h*d)^3) :
    (2*u-3*d)^2+3*(x-y)^2=3*h*(2*w+h*d)^2+(h^3-28)*d^2 := by
  rw [show y= -d-x by omega] at eqn ⊢; unfold core at eqn
  apply mul_left_cancel₀ hn; linear_combination 4*eqn

/-- For the chosen pair sum, the residue of the third-coordinate shift is
forced, including when the integer target has sign −3 modulo 9. -/
theorem shift_mod_three {h u d w x y : ℤ} (prim : ¬3∣u) (sum : x+y= -d)
    (target : core u d w≡3 [ZMOD 9]) (eqn : core u d w=x^3+y^3+(w+h*d)^3) :
    d≡1 [ZMOD 3] ∧ w≡ -1 [ZMOD 3] ∧ h≡2 [ZMOD 3] := by
  have all := eqn ▸ target
  have xx := first_mod_three all
  have yy := first_mod_three (x:=y) (y:=x) (z:=w+h*d) (by convert all using 1; ring)
  have ww := first_mod_three (x:=w+h*d) (y:=x) (z:=y) (by convert all using 1; ring)
  have dd : d≡1 [ZMOD 3] := by change x%3=1 at xx; change y%3=1 at yy; change d%3=1; omega
  have dz : (d:ZMod 3)=1 := (ZMod.intCast_eq_intCast_iff _ 1 3).2 dd
  have z3 : (3:ZMod 3)=0 := by decide
  have z9 : (9:ZMod 3)=0 := by decide
  have uz : (u:ZMod 3)≠0 := fun h => prim ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 h)
  have usq : (u:ZMod 3)^2=1 := (show ∀ u : ZMod 3, u≠0 → u^2=1 by decide +kernel) _ uz
  have vzero : ((core u d w:ℤ):ZMod 3)=0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2
    change core u d w%9=3 at target; omega
  have wz : (w:ZMod 3)= -1 := by
    unfold core at vzero; push_cast at vzero
    rw [dz,z3,z9,usq,show (w:ZMod 3)^3=w from (show ∀ w : ZMod 3, w^3=w by decide +kernel) w] at vzero
    linear_combination vzero
  have v := (ZMod.intCast_eq_intCast_iff _ 1 3).2 ww
  have hz : (h:ZMod 3)=2 := by push_cast at v; rw [dz,wz] at v; linear_combination v
  exact ⟨dd,(ZMod.intCast_eq_intCast_iff _ (-1) 3).1 (by simpa using wz),(ZMod.intCast_eq_intCast_iff _ 2 3).1 hz⟩

/-- Away from the all-zero vector the rational projective boundary requires
shift 4. The two Fermat cubics at target zero are governed by FLT₃. -/
theorem boundary (h u d w x y : ℚ) (sum : x+y= -d) (old : core u d w=0)
    (new : x^3+y^3+(w+h*d)^3=0)
    (Q : (2*u-3*d)^2+3*(x-y)^2=3*h*(2*w+h*d)^2+(h^3-28)*d^2) :
    h=4 ∨ (u=0 ∧ d=0 ∧ w=0 ∧ x=0 ∧ y=0) := by
  by_cases dz : d=0
  · right; subst d
    have wz : w=0 := by simpa [core] using old
    subst w; norm_num at sum Q
    have uz : u=0 := by nlinarith [sq_nonneg u,sq_nonneg (x-y)]
    exact ⟨uz,rfl,rfl,by nlinarith [sq_nonneg (x-y)],by nlinarith [sq_nonneg (x-y)]⟩
  have flt := fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree
  have pair {a b c s : ℚ} (sn : s≠0) (S : a+b=s) (eq : a^3+b^3+c^3=0) : c= -s := by
    have cn : c≠0 := by
      intro z; rw [z] at eq; apply sn
      have cube : a^3=(-b)^3 := by linear_combination eq
      have same : a= -b := (Odd.strictMono_pow (by decide : Odd 3)).injective cube
      linear_combination -S+same
    have av : a=0 ∨ b=0 := by by_contra! no; exact flt a b (-c) no.1 no.2 (neg_ne_zero.mpr cn) (by linear_combination eq)
    rcases av with rfl|rfl <;> simp at S eq <;> apply (Odd.strictMono_pow (by decide : Odd 3)).injective <;> rw [←S] <;> linear_combination eq
  have base : 3*w= -(9*d) := by
    apply pair (a:=u+3*d) (b:=6*d-u) (mul_ne_zero (by decide) dz) (by ring)
    unfold core at old; linear_combination 27*old
  have moved := pair (neg_ne_zero.mpr dz) sum new
  left; apply mul_right_cancel₀ dz; linear_combination moved-base/3

private theorem gap {s k : ℤ} (kp : 0≤k) (lo : k^2<s^2) (hi : s^2<(k+1)^2) : False := by
  by_cases h : |s|≤k
  · have he := pow_le_pow_left₀ (abs_nonneg s) h 2
    rw [sq_abs] at he; omega
  have he := pow_le_pow_left₀ (show 0≤k+1 by omega) (by omega : k+1≤|s|) 2
  rw [sq_abs] at he; omega

/-- At d=−394 and target 114, the common root test leaves five integer
values of `w`, none of which yields the first square. -/
theorem no_integral_at_neg394 (u w x y : ℤ) (sum : x+y=394) (old : core u (-394) w=114) :
    x^3+y^3+(w-1970)^3≠114 := by
  intro new
  unfold core at old
  have lo : 5≤w := by
    by_contra! h
    have cmp := mul_nonneg (by omega : 0≤4-w) (show 0≤w^2+4*w+16 by nlinarith [sq_nonneg (w+2)])
    nlinarith [sq_nonneg (2*u+1182)]
  have hi : w≤1974 := by
    by_contra! h
    have hp := pow_le_pow_left₀ (show (0:ℤ)≤5 by decide) (show 5≤w-1970 by omega) 3
    rw [show y=394-x by omega] at new
    nlinarith [sq_nonneg (x-197)]
  have res : (w:ZMod 394)^3=114 := by
    have e := congrArg (Int.castRingHom (ZMod 394)) old
    have z : (394:ZMod 394)=0 := by decide
    simpa [z] using e
  have wmod : (w:ZMod 394)=164 := (show ∀ r : ZMod 394, r^3=114 → r=164 by decide +kernel) w res
  have ww := (ZMod.intCast_eq_intCast_iff w 164 394).1 wmod
  change w%394=164 at ww
  rcases (show w=164 ∨ w=558 ∨ w=952 ∨ w=1346 ∨ w=1740 by omega) with rfl|rfl|rfl|rfl|rfl
  · nlinarith [sq_nonneg (2*u+1182)]
  · nlinarith [sq_nonneg (2*u+1182)]
  · apply gap (s:=2*u+1182) (k:=2137) (by decide) <;> nlinarith only [old]
  · apply gap (s:=2*u+1182) (k:=4534) (by decide) <;> nlinarith only [old]
  · apply gap (s:=2*u+1182) (k:=7020) (by decide) <;> nlinarith only [old]

/-- The second elliptic quotient depends only on the new pair sum.
At `n=114,d=−394` its constant is `−1616061335672254464`. -/
theorem pair_mordell (n d w x y : ℚ) (sum : x+y= -d) (rep : n=x^3+y^3+w^3) :
    (36*d^2*(x-y))^2=(12*d*w)^3-432*d^3*(4*n+d^3) := by
  rw [rep,show y= -d-x by linarith only [sum]]; ring

/-- Both affine square conditions at pair-sum parameter −1 and shift 8
map to elliptic curves with certified zero Mordell–Weil groups. This lemma
checks the maps, with the external rank certificates kept separate. -/
theorem mordell_eight (u w x y : ℚ) (old : core u (-1) w=114) (sum : x+y=1)
    (new : x^3+y^3+(w-8)^3=114) :
    (4*(2*u+3))^2=(4*w)^3-7728 ∧ (36*(x-y))^2=(-12*(w-8))^3+196560 := by
  unfold core at old; rw [show y=1-x by linarith only [sum]] at new ⊢
  exact ⟨by linear_combination -64*old,by linear_combination 1728*new⟩

end ThreeCubesResearch.RamifiedShift114
