import Dec30QCDiv
import Dec30QCHigh

/-! A three-adically integral image at level 3m forces s and b to be units
and the parameter y to equal −1 in the residue field. -/
namespace ThreeCubesResearch.QC

variable {a b c m r s i j l u w k : ℤ}

theorem cube_residue (a : ℤ) : 3∣a^3-a := by
  rw [show a^3-a=(a-1)*a*(a+1) by ring]
  rcases (show 3∣a-1 ∨ 3∣a ∨ 3∣a+1 by omega) with h|h|h
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _
  · exact dvd_mul_of_dvd_right h _

theorem lift_cube (h : 3∣a-b) : 9∣a^3-b^3 := by
  obtain ⟨d,hd⟩ := h
  refine ⟨d*b^2 + 3*d^2*b + 3*d^3,?_⟩
  rw [show a=b+3*d by omega]
  ring

private theorem avoid (hab : IsCoprime a b)
    (hm : ¬3∣m) (hc : ¬3∣c) (hb : b≠0) (hr : r≠0) (hs : s≠0)
    (hrs : IsCoprime r s) (h : Image a b r s c m i j l) :
    ¬3∣a^3-b^3 := by
  intro h₁
  have ha : ¬3∣a := by
    intro h₂
    have hn := Int.prime_three.coprime_iff_not_dvd.mp (hab.of_isCoprime_of_dvd_left h₂)
    have h₃ := dvd_pow h₂ (by decide : (3:ℕ)≠0)
    have h₄ := unit_pow 3 hn
    omega
  have hv : ¬3∣b^3 := by
    have ht := unit_pow 3 ha
    omega
  have ht : 3∣a-b := by
    have := cube_residue a
    have := cube_residue b
    omega
  obtain ⟨w,hw⟩ := lift_cube ht
  have he : a^3=b^3+9*w := by omega
  obtain ⟨hu,hd⟩ := shifted_scale hm hc hb hr hs h he
  rw [p_shift he,show (3:ℤ)^25*s^9=3^18*(3^7*s^9) by ring] at hd
  apply high hv ha hs (valid_scale hm hrs) hu (w:=w)
  rw [mul_assoc 3 m (r^3)] at hd
  exact cancel_partial (by decide : (3:ℤ)^18≠0) hd

theorem three (hab : IsCoprime a b)
    (hm : ¬3∣m) (hc : ¬3∣c) (hb : b≠0) (hr : r≠0) (hs : s≠0)
    (hrs : IsCoprime r s) (h : Image a b r s c m i j l) :
    ¬3∣s ∧ ¬3∣b ∧ 3∣a+b ∧ 3^10∣pNum a b (3*m*r^3) s := by
  have hv := avoid hab hm hc hb hr hs hrs h
  have hk := valid_scale hm hrs
  obtain ⟨hu,hd⟩ := regular_scale hm hc hb hr hs h
  have ht : 3∣a*(a^3-b^3) → ¬3∣p2 (a^3) (b^3) := by
    intro h₁ h₂
    have ha := (Int.prime_three.dvd_or_dvd h₁).resolve_right hv
    have ha' := dvd_pow ha (by decide : (3:ℕ)≠0)
    have h₃ : ¬3∣a^3+b^3 := by omega
    have hn := unit_mul (unit_pow 9 hv) (unit_pow 3 h₃)
    have he := p2_residue (a^3) (b^3)
    omega
  have h₁ : 3^10∣pNum a b (3*m*r^3) s := cancel_unit hu (dvd_trans (dvd_mul_right _ _) hd)
  rw [mul_assoc 3 m (r^3)] at hd
  have us := scale_unit hs hk.1 (by decide : ¬(3:ℤ)∣64) ht hu
    (p:=p0 (a^3) (b^3)) (q:=p1 (a^3) (b^3)) (e:=p3 (a^3) (b^3)) (f:=p4 (a^3) (b^3))
    (dvd_trans (mul_dvd_mul_right (show (3:ℤ)^6∣3^10 by decide) (s^9)) hd)
  rw [mul_assoc 3 m (r^3)] at h₁
  unfold pNum whole at h₁
  have h₀ := poly_const us (dvd_trans (show (3:ℤ)∣3^10 by decide) h₁)
  have he := p0_residue (a^3) (b^3)
  have hd' : 3∣(a^3-b^3)^9*(a^3+b^3)^3 := by omega
  have hu' := Int.prime_three.dvd_of_dvd_pow
    ((Int.prime_three.dvd_or_dvd hd').resolve_left (unit_pow 9 hv))
  have := cube_residue a
  have := cube_residue b
  exact ⟨us,by omega,by omega,by rw [mul_assoc 3 m (r^3)]; exact h₁⟩

#print axioms three

end ThreeCubesResearch.QC
