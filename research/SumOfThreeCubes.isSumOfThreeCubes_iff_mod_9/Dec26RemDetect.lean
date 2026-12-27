import Dec26RemCore

/-! The residue of a contracted cubic detects the three coefficient digits
successively at the ramified prime. -/
namespace ThreeCubesResearch.CuspRem

variable {a b c s m z d r : ℤ}

theorem detect_ab (hs : ¬3∣s) (hm : ¬3∣m) (h : 9∣third (3*m) a b c s) :
    3∣a ∧ 3∣b := by
  have hp := Int.prime_three
  obtain ⟨w,hw⟩ := h
  unfold third at hw
  have h₀ : 3∣a^3*s := by
    refine ⟨3*w-(a^2*b*s^2+3*a^2*c*m+3*a*b^2*m+6*a*b*c*m*s+3*a*c^2*m*s^2+
      b^3*m*s+3*b^2*c*m*s^2+9*b*c^2*m^2+3*c^3*m^2*s),?_⟩
    linear_combination hw
  have ha := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp h₀).resolve_right hs)
  refine ⟨ha,?_⟩
  obtain ⟨A,rfl⟩ := ha
  have h₁ : 3 ∣ b^3*(m*s) := by
    refine ⟨w-(3*A^3*s+3*A^2*b*s^2+9*A^2*c*m+3*A*b^2*m+6*A*b*c*m*s+
      3*A*c^2*m*s^2+b^2*c*m*s^2+3*b*c^2*m^2+c^3*m^2*s),?_⟩
    apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
    linear_combination hw
  have hb := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp h₁).resolve_right
    (fun t => (hp.dvd_mul.mp t).elim hm hs))
  exact hb

theorem detect (hs : ¬3∣s) (hm : ¬3∣m) (h : 27∣third (3*m) a b c s) :
    3∣a ∧ 3∣b ∧ 3∣c := by
  have hp := Int.prime_three
  obtain ⟨ha,hb⟩ := detect_ab hs hm (dvd_trans (by decide : (9:ℤ)∣27) h)
  refine ⟨ha,hb,?_⟩
  obtain ⟨A,rfl⟩ := ha
  obtain ⟨B,rfl⟩ := hb
  obtain ⟨w,hw⟩ := h
  unfold third at hw
  have h₂ : 3 ∣ c^3*(m^2*s) := by
    refine ⟨w-(A^3*s+3*A^2*B*s^2+3*A^2*c*m+9*A*B^2*m+6*A*B*c*m*s+
      A*c^2*m*s^2+3*B^3*m*s+3*B^2*c*m*s^2+3*B*c^2*m^2),?_⟩
    apply mul_left_cancel₀ (by decide : (9:ℤ)≠0)
    linear_combination hw
  exact hp.dvd_of_dvd_pow ((hp.dvd_mul.mp h₂).resolve_right
    (fun t => (hp.dvd_mul.mp t).elim (fun j => hm (hp.dvd_of_dvd_pow j)) hs))

theorem impossible_integral (hs : ¬3∣s) (hm : ¬3∣m) (hd : 3∣d) (hz : ¬3∣z)
    (hr : 0<r) (he : z*r^2= -3*second (3*m) a b c s)
    (hf : d*r^3=6*third (3*m) a b c s) : False := by
  induction hk : r.natAbs using Nat.strong_induction_on generalizing r a b c with
  | h k ih =>
    have h₀ : 3∣z*r^2 := ⟨-second (3*m) a b c s,by linear_combination he⟩
    have h₁ := Int.prime_three.dvd_of_dvd_pow ((Int.prime_three.dvd_mul.mp h₀).resolve_left hz)
    obtain ⟨R,rfl⟩ := h₁
    obtain ⟨l,hl⟩ := hd
    have ht : 27∣third (3*m) a b c s := by
      have h' : 27∣2*third (3*m) a b c s := by
        refine ⟨l*R^3,?_⟩
        apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
        linear_combination -hf+27*R^3*hl
      exact (show IsCoprime (27:ℤ) 2 from ⟨1,-13,by norm_num⟩).dvd_of_dvd_mul_left h'
    obtain ⟨⟨A,rfl⟩,⟨B,rfl⟩,⟨C,rfl⟩⟩ := detect hs hm ht
    refine ih R.natAbs (by omega) (r:=R) (a:=A) (b:=B) (c:=C) (by omega) ?_ ?_ rfl
    · unfold second at he ⊢
      apply mul_left_cancel₀ (by decide : (9:ℤ)≠0)
      linear_combination he
    · unfold third at hf ⊢
      apply mul_left_cancel₀ (by decide : (27:ℤ)≠0)
      linear_combination hf

#print axioms detect
#print axioms impossible_integral

end ThreeCubesResearch.CuspRem
