import Dec26RemUnitForms
import Dec26RemPrimitive

/-! The parameter t can be chosen on the required line modulo three
simultaneously with the condition at F. -/
namespace ThreeCubesResearch.CuspRem.UnitLevel

variable {n L s z F v k w d t c : ℤ}

private theorem line_table : ∀ n s t c : ZMod 3, n≠0 → s^3-4*n≠0 →
    t+n=0 → -s^2*t+n*t^2+s=(s^3-4*n)*c →
    1-s*(t+s*c)+c=0 ∧ t+s*c-n*c=0 := by decide

theorem line (hn : ¬3∣n) (hF : F=s^3-4*n) (hc : IsCoprime F (6*s))
    (ht : 3∣t+n) (hh : 3*z-s^2*t+n*t^2+s=F*c) :
    ∃ u b : ℤ, 1-s*(t+s*c)=3*u-c ∧ t+s*c=n*c+3*b := by
  have hp : ¬3∣F := fun h => Int.prime_three.not_isUnit
    (hc.isUnit_of_dvd' h ⟨2*s,by ring⟩)
  have hs := mt (ZMod.intCast_zmod_eq_zero_iff_dvd F 3).mp hp
  rw [hF] at hs
  push_cast at hs
  have h₀ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr ht
  push_cast at h₀
  have h₁ : -(s:ZMod 3)^2*t+n*(t:ZMod 3)^2+s=((s:ZMod 3)^3-4*n)*c := by
    rw [hF] at hh
    have e := congrArg (Int.castRingHom (ZMod 3)) hh
    simpa [show (3:ZMod 3)=0 by decide,map_ofNat] using e
  obtain ⟨h₂,h₃⟩ := line_table n s t c (mt (ZMod.intCast_zmod_eq_zero_iff_dvd n 3).mp hn)
    hs h₀ h₁
  obtain ⟨u,hu⟩ : 3∣1-s*(t+s*c)+c :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (by push_cast; exact h₂)
  obtain ⟨b,hb⟩ : 3∣t+s*c-n*c :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (by push_cast; exact h₃)
  exact ⟨u,b,by linear_combination hu,by linear_combination hb⟩

theorem choose_L (hn : ¬3∣n) : ∃ L : ℤ, n^2=1+3*L := by
  have h : 3∣n^2-1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    push_cast
    exact (by decide : ∀ x : ZMod 3, x≠0 → x^2-1=0) _
      (mt (ZMod.intCast_zmod_eq_zero_iff_dvd n 3).mp hn)
  obtain ⟨L,hL⟩ := h
  exact ⟨L,by omega⟩

theorem seed (hn : ¬3∣n) (hL : n^2=1+3*L) (hF : F=s^3-4*n)
    (hc : IsCoprime F (6*s)) (hz : z=F*k-3*s*v^2) :
    ∃ u b c g : ℤ, Z n L u b c s=z ∧
      2*(3*u-c)+(n*c+3*b)*s+c*s^2=6*v+F*g := by
  have h4 := (factors hc).1
  have h3 : IsCoprime F (3*s) := by
    rw [show 6*s=2*(3*s) by ring] at hc
    exact hc.of_mul_right_right
  obtain ⟨i,j,he⟩ := h3
  let t := 3*j*(2-6*v+s*n)-n
  let g := i*(2-6*v+s*n)
  have ht : 2-s*t=6*v+F*g := by
    unfold t g
    linear_combination -(2-6*v+s*n)*he
  have h : F∣3*z-s^2*t+n*t^2+s := by
    apply h4.dvd_of_dvd_mul_left
    refine ⟨12*k+s*g*(2-s*t+6*v)-t^2,?_⟩
    linear_combination 12*hz+s*(2-s*t+6*v)*ht+t^2*hF
  obtain ⟨c,hh⟩ := h
  obtain ⟨u,b,hu,hb⟩ := line hn hF hc (show 3∣t+n from
    ⟨j*(2-6*v+s*n),by unfold t; ring⟩) hh
  refine ⟨u,b,c,g,?_,?_⟩
  · apply mul_left_cancel₀ (by decide : (-12:ℤ)≠0)
    rw [←second_scale u b c s hL,←hu,←hb]
    unfold second
    linear_combination 4*hh+4*c*hF
  · rw [←hu,←hb]
    linear_combination ht

#print axioms line
#print axioms seed

end ThreeCubesResearch.CuspRem.UnitLevel
