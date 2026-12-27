import Dec27TripStrong

/-! Uniform estimates in the whole negative range a cubed less than minus n. -/
namespace ThreeCubesResearch.NormPell.Trip
namespace Return

variable {n S W Z : ℤ} {a s w : ℚ} (r : Contact n a s w S W)
include r

theorem Contact.band (he : a^3+(n:ℚ)<0)
    (hz : a^2*denom (n:ℚ) a s w*Z=thirdNum (n:ℚ) a s w) :
    0 < a^2*(Z-a) ∧ a^2*(Z-a) < n-a^3 := by
  have hn : 0<(n:ℚ) := by exact_mod_cast r.level
  have hs := r.pair
  have hw := r.diff
  have ha : 0 < (n:ℚ)-a^3 := by linarith only [he,hn]
  have hc : 0 < 5*n-4*a^3 := by linarith only [he,hn]
  have hd : 0 < denom (n:ℚ) a s w := by unfold denom;positivity
  constructor
  · refine pos_of_mul_pos_right ?_ hd.le
    rw [Contact.delta hz]
    have t := neg_pos.mpr he
    linarith only [show 0 < ((n:ℚ)-a^3)*(-(a^3+n))*w^2 by positivity]
  · refine lt_of_mul_lt_mul_left ?_ hd.le
    rw [Contact.delta hz]
    unfold denom
    linarith only [show 0 < (n:ℚ)*(n-a^3)*(s^2+3*w^2) by positivity]

theorem Contact.negative (he : a^3+(n:ℚ)<0) :
    n*(a.den:ℤ)^3 < -a.num^3 ∧ -a.num^3 < 24*n^5 ∧
      w.num^2 ≤ 3*n*(n*(a.den:ℤ)^3-a.num^3) ∧
      (w.den:ℤ)^2 ≤ |a.num^3+n*(a.den:ℤ)^3| * |S| := by
  obtain ⟨z,hz,_⟩ := r.output
  have m := r.move (by exact_mod_cast a.den_pos) (by exact_mod_cast w.den_pos)
    a.isCoprime_num_den w.isCoprime_num_den (by simp) (by simp) hz
  have hn := r.level
  have hd := a.den_pos
  have hp : 0 < (a.den:ℚ)^3 := by positivity
  obtain ⟨l,u⟩ := r.band he hz
  have hf : n*(a.den:ℤ)^3 < -a.num^3 := by
    suffices (n:ℚ)*a.den^3 < -(a.num:ℚ)^3 by exact_mod_cast this
    rw [←Rat.mul_den_eq_num]
    linarith only [mul_neg_of_neg_of_pos he hp]
  let T := a.num^2*((a.den:ℤ)*z-a.num)
  have ht : 0 < T := by
    suffices 0 < (a.num:ℚ)^2*(a.den*z-a.num) by unfold T;exact_mod_cast this
    rw [←Rat.mul_den_eq_num]
    linarith only [mul_pos l hp]
  have hu : T < n*(a.den:ℤ)^3-a.num^3 := by
    suffices (a.num:ℚ)^2*(a.den*z-a.num)<n*(a.den:ℚ)^3-(a.num:ℚ)^3 by
      unfold T;exact_mod_cast this
    rw [←Rat.mul_den_eq_num]
    linarith only [mul_lt_mul_of_pos_right u hp]
  have hnz : S≠0 := by
    intro bad
    have e : 3*n*(w.den:ℤ)^2*T=0 := by simpa [bad,T] using m.sq
    have := w.den_pos
    exact (by positivity : 3*n*(w.den:ℤ)^2*T ≠ 0) e
  refine ⟨hf,?_,?_,?_⟩
  · have hB := ht.trans hu
    have bn := m.height ht.ne'
    change a.num^6 * _ ≤ 12*n^5*|T|^3 at bn
    rw [abs_of_pos ht] at bn
    have c := pow_lt_pow_left₀ hu ht.le (by decide : 3≠0)
    have d : a.num^6 < 12*n^5*(n*(a.den:ℤ)^3-a.num^3) := by
      refine lt_of_mul_lt_mul_right ?_ (sq_nonneg (n*(a.den:ℤ)^3-a.num^3))
      linarith only [bn,mul_lt_mul_of_pos_left c (show 0<n^5 by positivity)]
    have ha : 0 < -a.num^3 := lt_trans (by positivity) hf
    refine lt_of_mul_lt_mul_right ?_ ha.le
    linarith only [d,mul_lt_mul_of_pos_left hf (show 0<n^5 by positivity)]
  · exact (Int.le_of_dvd (show 0<3*n*T by positivity) m.divides.1).trans
      (mul_le_mul_of_nonneg_left hu.le (by positivity))
  · have v : a.num^3+n*(a.den:ℤ)^3 ≠ 0 := by linarith only [hf]
    rw [←abs_mul]
    exact Int.le_of_dvd (abs_pos.mpr (mul_ne_zero v hnz)) ((dvd_abs _ _).mpr m.divides.2)

#print axioms Contact.negative

end Return
end ThreeCubesResearch.NormPell.Trip
