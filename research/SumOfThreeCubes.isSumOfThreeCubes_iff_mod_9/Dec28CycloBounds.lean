import Dec28CycloSmall

/-! Upper and lower estimates for the auxiliary integer. -/
namespace ThreeCubesResearch.CycloGap

variable {C r H p U V T M : ℤ}

theorem small_error (h : 2≤C) (hr : C^8<r) (hp : C^16*r^3<p^2)
    (e : V^2≤C*p^2*r^4) : 4*C*V^2≤p^4*r := by
  have hc : 0<C := by omega
  have hr' : 0<r := lt_trans (pow_pos hc _) hr
  have t : 4≤C^2 := (show 4≤(2:ℤ)^2 by decide).trans (by gcongr)
  have u : C^4≤C^16 := pow_le_pow_right₀ (by omega) (by decide)
  calc
    _ ≤ C^2*C*(C*p^2*r^4) := by gcongr
    _ = C^4*(r^3)*(p^2*r) := by ring
    _ ≤ C^16*(r^3)*(p^2*r) := by gcongr
    _ ≤ p^2*(p^2*r) := by gcongr
    _ = p^4*r := by ring

theorem paired (h : 2≤C) (hr : C^8<r) (hp : C^16*r^3<p^2)
    (tn : p^4≤C*T^2) (tx : T^2≤C*p^4)
    (un : p^4*r≤C*U^2) (ux : U^2≤C*p^4*r)
    (de : T*H=U+V) (e : V^2≤C*p^2*r^4)
    (hm : M^2≤C^2) (dv : p∣H^3-M) : False := by
  have hc : 0<C := by omega
  have hr' : 0<r := lt_trans (pow_pos hc _) hr
  have p2 : 0<p^2 := lt_trans (by positivity) hp
  have p4 : 0<p^4 := by rw [show p^4=(p^2)^2 by ring]; positivity
  have y := small_error h hr hp e
  have y' : V^2 ≤ C*p^4*r := by
    have l : V^2≤4*C*V^2 := le_mul_of_one_le_left (sq_nonneg _) (by omega)
    exact (l.trans y).trans (by rw [mul_assoc];exact le_mul_of_one_le_left (by positivity) (by omega))
  have t : 4≤C^2 := (show 4≤(2:ℤ)^2 by decide).trans (by gcongr)
  apply strict h hr hp hm _ _ dv
  · have z : T^2*H^2≤4*C*p^4*r := by
      rw [← mul_pow,de]
      nlinarith only [sq_nonneg (U-V),ux,y']
    apply le_of_mul_le_mul_left _ p4
    calc
      _ ≤ C*T^2*H^2 := by gcongr
      _ = C*(T^2*H^2) := by ring
      _ ≤ C*(4*C*p^4*r) := by gcongr
      _ ≤ C*(C^2*C*p^4*r) := by gcongr
      _ = p^4*(C^4*r) := by ring
  have v : U^2≤2*(T^2*H^2)+2*V^2 := by
    rw [←mul_pow,de]
    nlinarith only [sq_nonneg (U+2*V)]
  have z : p^4*r≤4*C*T^2*H^2 := by
    nlinarith only [un,y,mul_le_mul_of_nonneg_left v (le_of_lt hc)]
  apply le_of_mul_le_mul_left _ p4
  calc
    _ ≤ 4*C*T^2*H^2 := z
    _ ≤ C^2*C*(C*p^4)*H^2 := by gcongr
    _ = p^4*(C^4*H^2) := by ring

#print axioms paired

end ThreeCubesResearch.CycloGap
