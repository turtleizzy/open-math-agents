import Dec26RemRamified

/-! A rational cubic correction with denominator prime to three cannot
repair the two remainders at the ramified levels. -/
namespace ThreeCubesResearch.CuspRem

variable {m a b c s r z d L : ℤ}

private theorem square_sum {u v : ℤ} (h : 3∣u^2+v^2) : 3∣v := by
  have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr h
  push_cast at h'
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
  exact (by decide : ∀ u v : ZMod 3, u^2+v^2=0 → v=0) _ _ h'

theorem final_digit (hs : ¬3∣s) (hm : ¬3∣m) (hz : 3∣z-m)
    (he : z*(3*r)^2= -3*second (3*m) (3*a) (3*b) c s) : 3∣c := by
  obtain ⟨l,hl⟩ := hz
  have h : 3∣m*(r^2+(s*c)^2) := by
    refine ⟨-(l*r^2+m*(2*a*c+3*b^2)+s*(a^2+2*m*b*c)+2*s^2*a*b),?_⟩
    apply mul_left_cancel₀ (by decide : (9:ℤ)≠0)
    unfold second at he
    linear_combination he-9*r^2*hl
  have hp := Int.prime_three
  exact (hp.dvd_mul.mp (square_sum ((hp.dvd_mul.mp h).resolve_left hm))).resolve_left hs

theorem no_den (hs : ¬3∣s) (hm : ¬3∣m) (hL : ¬3∣L) (hz : 3∣z-m)
    (hr : 0<r) (he : z*r^2= -3*second (3*m) a b c s)
    (hf : d*r^3=6*L*third (3*m) a b c s) : False := by
  induction hk : r.natAbs using Nat.strong_induction_on generalizing r a b c with
  | h k ih =>
    have hp := Int.prime_three
    have h₀ : 3∣z*r^2 := ⟨-second (3*m) a b c s,by linear_combination he⟩
    have h₁ := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp h₀).resolve_left (by omega))
    obtain ⟨R,rfl⟩ := h₁
    have ht : 9∣third (3*m) a b c s := by
      have h' : 9∣2*L*third (3*m) a b c s := by
        refine ⟨d*R^3,?_⟩
        apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
        linear_combination -hf
      have co : IsCoprime (3:ℤ) (2*L) := hp.coprime_iff_not_dvd.mpr
        (fun h => (hp.dvd_mul.mp h).elim (by norm_num) hL)
      have co' : IsCoprime (9:ℤ) (2*L) := by
        rw [show (9:ℤ)=3^2 by norm_num]
        exact co.pow_left
      exact co'.dvd_of_dvd_mul_left h'
    obtain ⟨⟨A,rfl⟩,⟨B,rfl⟩⟩ := detect_ab hs hm ht
    obtain ⟨C,rfl⟩ := final_digit hs hm hz he
    refine ih R.natAbs (by omega) (r:=R) (a:=A) (b:=B) (c:=C) (by omega) ?_ ?_ rfl
    · unfold second at he ⊢
      apply mul_left_cancel₀ (by decide : (9:ℤ)≠0)
      linear_combination he
    · unfold third at hf ⊢
      apply mul_left_cancel₀ (by decide : (27:ℤ)≠0)
      linear_combination hf

theorem no_good_den {a b c : ℚ} (hs : ¬3∣s) (hm : ¬3∣m) (hL : ¬3∣L) (hz : 3∣z-m)
    (he : -3*second (3*(m:ℚ)) a b c s=z)
    (hf : 6*(L:ℚ)*third (3*(m:ℚ)) a b c s=d) : False := by
  let r : ℤ := a.den*b.den*c.den
  have hr : 0<r := by
    have ha := a.den_pos
    have hb := b.den_pos
    have hc := c.den_pos
    unfold r
    positivity
  obtain ⟨A,hA⟩ := clear_one a (r:=r) ⟨b.den*c.den,by unfold r; ring⟩
  obtain ⟨B,hB⟩ := clear_one b (r:=r) ⟨a.den*c.den,by unfold r; ring⟩
  obtain ⟨C,hC⟩ := clear_one c (r:=r) ⟨a.den*b.den,by unfold r; ring⟩
  apply no_den (a:=A) (b:=B) (c:=C) hs hm hL hz hr
  · have h : (z:ℚ)*r^2= -3*second (3*(m:ℚ)) A B C s := by
      rw [←hA,←hB,←hC]
      unfold second at he ⊢
      linear_combination -(r:ℚ)^2*he
    unfold second at h ⊢
    exact_mod_cast h
  · have h : (d:ℚ)*r^3=6*L*third (3*(m:ℚ)) A B C s := by
      rw [←hA,←hB,←hC]
      unfold third at hf ⊢
      linear_combination -(r:ℚ)^3*hf
    unfold third at h ⊢
    exact_mod_cast h

#print axioms final_digit
#print axioms no_good_den

end ThreeCubesResearch.CuspRem
