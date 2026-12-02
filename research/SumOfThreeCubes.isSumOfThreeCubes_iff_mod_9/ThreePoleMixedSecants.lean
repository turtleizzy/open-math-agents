import TangentThreeCubeNecessity
import SecantsAtThree

/-! Mixed secants clear three for the additional classes ±2 modulo 9.
The result holds uniformly for the four admissible classes ±2 and ±3. -/
namespace ThreeCubesResearch.ThreePoleMixedSecants
open CubicPath TangentThreeCubeNecessity

def Target (n : ZMod 9) := n=2 ∨ n=3 ∨ n=6 ∨ n=7
instance (n : ZMod 9) : Decidable (Target n) := inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

private theorem finite : ∀ x y z : ZMod 9, Target (x^3+y^3+z^3) →
    red3 x+red3 y≠0 ∧ red3 y+red3 z≠0 ∧ red3 z+red3 x≠0 := by decide +kernel

private theorem twist : ∀ n d : ZMod 9, Target n → red3 d≠0 → Target (n*d^3) := by decide +kernel

private theorem pole : ∀ a b c : ZMod 9, a^3+b^3+c^3=0 →
    (red3 a≠0 ∨ red3 b≠0 ∨ red3 c≠0) →
    ((red3 a)^2=1 ∧ (red3 b)^2=1 ∧ (red3 c)^2=0) ∨
    ((red3 a)^2=0 ∧ (red3 b)^2=1 ∧ (red3 c)^2=1) ∨
    ((red3 a)^2=1 ∧ (red3 b)^2=0 ∧ (red3 c)^2=1) := by decide +kernel

private theorem zero_three (a : ℤ) : red3 (a:ZMod 9)=0 ↔ (3:ℤ)∣a := by
  rw [map_intCast]; exact ZMod.intCast_zmod_eq_zero_iff_dvd _ _

theorem unit_polar {n : ℤ} {P Q : Point ℤ} (hn : Target (n:ZMod 9))
    (hP : On n P) (hQ : On n Q) (hp : (3:ℤ)∣P 3)
    (hprim : ¬(3:ℤ)∣P 0 ∨ ¬(3:ℤ)∣P 1 ∨ ¬(3:ℤ)∣P 2) (hq : ¬(3:ℤ)∣Q 3) :
    ¬(3:ℤ)∣mix n P Q := by
  have eq9 (R : Point ℤ) (on : On n R) :
      (R 0:ZMod 9)^3+(R 1:ZMod 9)^3+(R 2:ZMod 9)^3=(n:ZMod 9)*(R 3:ZMod 9)^3 := by
    simpa only [Int.cast_add,Int.cast_pow,Int.cast_mul] using congrArg (fun x:ℤ => (x:ZMod 9)) on
  obtain ⟨t,ht⟩ := hp
  have dv : (9:ℤ)∣(P 3)^3 := ⟨3*t^3,by rw [ht];ring⟩
  have pd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).2 dv
  push_cast at pd
  have pp := eq9 P hP
  rw [pd,mul_zero] at pp
  have sh := pole _ _ _ pp (by
    rcases hprim with a | b | c
    · exact .inl ((zero_three _).not.mpr a)
    · exact .inr (.inl ((zero_three _).not.mpr b))
    · exact .inr (.inr ((zero_three _).not.mpr c)))
  have good := twist _ _ hn ((zero_three _).not.mpr hq)
  rw [←eq9 Q hQ] at good
  obtain ⟨hxy,hyz,hzx⟩ := finite _ _ _ good
  simp only [map_intCast] at sh hxy hyz hzx
  have ed : (P 3:ZMod 3)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 ⟨t,ht⟩
  intro dvd
  have m := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 dvd
  dsimp [mix] at m
  push_cast at m
  rcases sh with ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩
  · exact hxy (by simpa [h0,h1,h2,ed] using m)
  · exact hyz (by simpa [h0,h1,h2,ed] using m)
  · exact hzx (by simpa [h0,h1,h2,ed,add_comm] using m)

theorem mixed {n : ℤ} {P Q : Point ℤ} (hn : Target (n:ZMod 9))
    (hP : On n P) (hQ : On n Q) (hp : (3:ℤ)∣P 3)
    (hprim : ¬(3:ℤ)∣P 0 ∨ ¬(3:ℤ)∣P 1 ∨ ¬(3:ℤ)∣P 2) (hq : ¬(3:ℤ)∣Q 3) :
    ¬(3:ℤ)∣chord n P Q 3 := by
  have hu := unit_polar hn hP hQ hp hprim hq
  intro h
  have hx : 3 ∣ mix n Q P*P 3 := dvd_mul_of_dvd_right hp _
  have hd : 3 ∣ mix n P Q*Q 3 := (dvd_sub_right hx).mp h
  exact ((show Prime (3:ℤ) by norm_num).dvd_mul.mp hd).elim hu hq

theorem third_on_line {n s t : ℤ} {P Q : Point ℤ} (hn : Target (n:ZMod 9))
    (hP : On n P) (hQ : On n Q) (hp : 3 ∣ P 3)
    (hprim : ¬3 ∣ P 0 ∨ ¬3 ∣ P 1 ∨ ¬3 ∣ P 2) (hq : ¬3 ∣ Q 3)
    (hs : s≠0) (ht : t≠0) (hst : IsCoprime s t)
    (hr : On n (fun i => s*P i+t*Q i)) : ¬3 ∣ s*P 3+t*Q 3 := by
  have hid : (3*s*t)*(s*mix n P Q+t*mix n Q P)=0 := by
    unfold On at hP hQ hr
    unfold mix
    linear_combination hr-s^3*hP-t^3*hQ
  have he := (mul_eq_zero.mp hid).resolve_left (by positivity)
  have hu := unit_polar hn hP hQ hp hprim hq
  intro h
  have hd : 3 ∣ t*Q 3 := (dvd_add_right (dvd_mul_of_dvd_right hp s)).mp h
  have h3 : Prime (3:ℤ) := by norm_num
  have hdt := (h3.dvd_mul.mp hd).resolve_right hq
  have hds : 3 ∣ s*mix n P Q := by
    rw [show s*mix n P Q = -(t*mix n Q P) by linarith]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left hdt _)
  have hs3 := (h3.dvd_mul.mp hds).resolve_right hu
  obtain ⟨a,b,hab⟩ := hst
  have hh : (3:ℤ) ∣ 1 := hab ▸ dvd_add (dvd_mul_of_dvd_right hs3 _) (dvd_mul_of_dvd_right hdt _)
  norm_num at hh


#print axioms unit_polar
#print axioms mixed
#print axioms third_on_line
end ThreeCubesResearch.ThreePoleMixedSecants
