import Dec28EBInverse

namespace ThreeCubesResearch.BinaryContact

private theorem units9 : ∀ x y z : ZMod 9, 3*(x^3+y^3+z^3)=0 → x^3+y^3+z^3≠0 →
    3*x≠0 ∧ 3*z≠0 ∧ 3*(x+z)≠0 := by decide +kernel

set_option synthInstance.maxSize 2048 in
private theorem slope3 : ∀ p q x z : ZMod 3, ¬(p=0 ∧ q=0) → x≠0 → z≠0 → x+z≠0 →
    q*(2*p^3-q^3)*x-p*(4*p^3+q^3)*z=0 → p+q=0 ∧ p≠0 := by decide +kernel

private theorem lift9 : ∀ p q : ZMod 9, 3*(p+q)=0 → 3*p≠0 →
    8*p^6+q^6=0 ∧ q*(2*p^3-q^3)= -3 ∧ p*(4*p^3+q^3)=3 := by decide +kernel

theorem mul3_zero (x : ℤ) : 3*(x:ZMod 9)=0 ↔ 3∣x := by
  rw [← show ((3*x:ℤ):ZMod 9)=3*(x:ZMod 9) by push_cast; rfl,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num
  omega

theorem units {n x y z : ℤ} (e : x^3+y^3+z^3=n) (h : 3∣n) (u : ¬ 9∣n) :
    ¬3∣x ∧ ¬3∣z ∧ ¬3∣x+z := by
  have h₁ := (mul3_zero n).mpr h
  have h₂ : (n:ZMod 9)≠0 := fun f => u ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp f)
  rw [←e] at h₁ h₂
  push_cast at h₁ h₂
  rw [←mul3_zero,←mul3_zero,←mul3_zero,Int.cast_add]
  exact units9 x y z h₁ h₂

theorem slope {p q x z : ℤ} (cp : IsCoprime p q) (u : ¬3∣x ∧ ¬3∣z ∧ ¬3∣x+z)
    (dp : 3∣left4 p q x z) : 3∣p+q ∧ ¬ 3∣p := by
  have eq (a : ℤ) : (a:ZMod 3)=0 ↔ 3 ∣ a := ZMod.intCast_zmod_eq_zero_iff_dvd ..
  have r : ¬ ((p:ZMod 3)=0 ∧ (q:ZMod 3)=0) := by
    rintro ⟨a,b⟩
    obtain ⟨f,g,t⟩ := cp
    have w := congrArg (fun k : ℤ => (k:ZMod 3)) t
    simp [a,b] at w
  have e := (eq _).mpr dp
  unfold left4 at e
  push_cast at e
  rw [←eq,←eq,←eq,Int.cast_add] at u
  rw [←eq,←eq,Int.cast_add]
  exact slope3 p q x z r u.1 u.2.1 u.2.2 e

theorem lift {p q x z : ℤ} (sp : 3∣p+q ∧ ¬3∣p) (xz : ¬3∣x+z) :
    9∣h6 p q ∧ ¬9∣left4 p q x z := by
  rw [←mul3_zero,←mul3_zero,Int.cast_add] at sp
  obtain ⟨g,i,j⟩ := lift9 p q sp.1 sp.2
  have eq (a : ℤ) : (a:ZMod 9)=0 ↔ 9 ∣ a := ZMod.intCast_zmod_eq_zero_iff_dvd ..
  rw [←eq,←eq]
  unfold h6 left4
  push_cast
  refine ⟨g,?_⟩
  intro e
  rw [i,j] at e
  apply xz
  rw [←mul3_zero,Int.cast_add]
  linear_combination -e

#print axioms units
#print axioms slope
#print axioms lift

end ThreeCubesResearch.BinaryContact
