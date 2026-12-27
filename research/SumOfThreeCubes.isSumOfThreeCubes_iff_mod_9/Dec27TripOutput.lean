import Dec27TripPole

/-! Integral output sum and difference force an integral third coordinate. -/
namespace ThreeCubesResearch.NormPell.Trip
namespace Return

theorem four_cube {c : ℤ} {x : ℚ} (e : 4*x^3=c) : ∃ z : ℤ, x=z := by
  have q : 4*(x.num:ℚ)^3=c*(x.den:ℚ)^3 := by
    rw [←Rat.mul_den_eq_num]
    linear_combination (x.den:ℚ)^3*e
  have h : 4*x.num^3=c*(x.den:ℤ)^3 := by exact_mod_cast q
  have d : (x.den:ℤ)^3∣4 := by
    apply (x.isCoprime_num_den.symm.pow_left (m:=3) |>.pow_right (n:=3)).dvd_of_dvd_mul_right
    exact ⟨c,by rw [h,mul_comm]⟩
  have de := Int.le_of_dvd (by decide : (0:ℤ)<4) d
  have hd := x.den_pos
  have hw : x.den=1 := by
    by_contra! hn
    have w := pow_le_pow_left₀ (by decide : (0:ℤ)≤2) (show (2:ℤ) ≤ x.den by omega) 3
    omega
  exact ⟨x.num,by simpa only [hw,Nat.cast_one,mul_one] using Rat.mul_den_eq_num x⟩

variable {n S W : ℤ} {a s w : ℚ} (r : Contact n a s w S W)
include r

theorem Contact.ne : a≠0 := by
  intro h
  have e := r.sub
  have k := r.diff
  have hn : 0 < (n:ℚ) := by exact_mod_cast r.level
  rw [h] at e
  unfold diffNum at e
  have p : 8*(n:ℚ)^2*w^3=0 := by linear_combination e
  exact (by positivity : 8*(n:ℚ)^2*w^3 ≠ 0) p

theorem Contact.output :
    ∃ Z : ℤ, a^2*denom (n:ℚ) a s w*Z=thirdNum (n:ℚ) a s w ∧
    S*(S^2+3*W^2)+4*Z^3=4*n := by
  let z := thirdNum (n:ℚ) a s w/(a^2*denom (n:ℚ) a s w)
  have d := r.regular
  have ha := r.ne
  have he : a^2*denom (n:ℚ) a s w*z=thirdNum (n:ℚ) a s w :=
    mul_div_cancel₀ _ (by positivity)
  have e := Trip.level r.source
  rw [←he,←r.add,←r.sub] at e
  have hz : 4*z^3=((4*n-S*(S^2+3*W^2):ℤ):ℚ) := by
    apply mul_left_cancel₀ (show 3*a^6*(denom (n:ℚ) a s w)^3≠0 by positivity)
    push_cast
    linear_combination e
  obtain ⟨Z,hZ⟩ := four_cube hz
  rw [hZ] at he hz
  refine ⟨Z,he,?_⟩
  have hZ3 : 4*Z^3=4*n-S*(S^2+3*W^2) := by exact_mod_cast hz
  linarith only [hZ3]

#print axioms Contact.output

end Return
end ThreeCubesResearch.NormPell.Trip
