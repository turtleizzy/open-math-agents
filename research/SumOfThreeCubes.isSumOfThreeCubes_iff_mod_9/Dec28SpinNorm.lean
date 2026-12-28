import Dec28SpinBox

/-! Four times the box scale bounds the pure cubic norm. -/
namespace ThreeCubesResearch.Spin
open Matrix Dec26GCMatrix NormGrid

private theorem first_negative {x y z t B : ℤ} (hb : 0 < B) (hx : x < 0)
    (hy : |y| ≤ B) (hz : |z| ≤ B) (ht : t < 0) (he : t^3 = x*y*z) :
    x+y+z-3*t ≤ 4*B := by
  have hyz : y*z ≤ B^2 := by
    calc
      _ ≤ |y*z| := le_abs_self _
      _ ≤ B*B := by rw [abs_mul]; gcongr
      _ = _ := by ring
  have h0 := mul_le_mul_of_nonpos_left hyz hx.le
  have h1 : (B+t)^2*(2*B-t) ≥ 0 :=
    mul_nonneg (sq_nonneg _) (by omega)
  have h2 : x-3*t ≤ 2*B := by
    apply le_of_mul_le_mul_right _ (show 0 < B^2 by positivity)
    linear_combination h0 + h1 - he
  have := le_abs_self y
  have := le_abs_self z
  omega

private theorem upper {x y z t B : ℤ} (hb : 0 < B)
    (hx : |x| ≤ B) (hy : |y| ≤ B) (hz : |z| ≤ B) (he : t^3=x*y*z) :
    x+y+z-3*t ≤ 4*B := by
  by_cases ht : t < 0
  · by_cases ex : x < 0
    · exact first_negative hb ex hy hz ht he
    by_cases ey : y < 0
    · rw [add_comm x y]
      exact first_negative hb ey hx hz ht (by rw [he]; ring)
    by_cases ez : z < 0
    · rw [add_comm (x+y) z, ← add_assoc]
      exact first_negative hb ez hx hy ht (by rw [he]; ring)
    have hp : x*y*z ≥ 0 := by
      push Not at ex ey ez
      positivity
    have h := mul_neg_of_neg_of_pos ht (sq_pos_of_ne_zero ht.ne)
    nlinarith
  exact le_trans (sub_le_self _ (mul_nonneg (by decide) (not_lt.mp ht))) (by
    linarith [(le_abs_self _).trans hx, (le_abs_self _).trans hy, (le_abs_self _).trans hz])

theorem cubic_bound {n a b c B : ℤ} (hb : 0 < B)
    (h0 : |a|^3 ≤ B) (h1 : |n| * |b|^3 ≤ B) (h2 : |n|^2*|c|^3 ≤ B) :
    |N n ⟨a,b,c⟩| ≤ 4*B := by
  have ha : |a^3| ≤ B := by rwa [abs_pow]
  have hd : |n*b^3| ≤ B := by rwa [abs_mul, abs_pow]
  have hc : |n^2*c^3| ≤ B := by rwa [abs_mul, abs_pow, abs_pow]
  have hh := upper (t:=n*a*b*c) hb ha hd hc (by ring)
  have hm := upper (x:=-(a^3)) (y:=-(n*b^3)) (z:=-(n^2*c^3))
    (t:=-(n*a*b*c)) hb (by rwa [abs_neg]) (by rwa [abs_neg]) (by rwa [abs_neg]) (by ring)
  simp only [N]
  rw [abs_le]
  constructor <;> linarith

theorem small_adjugate {T : Mat} (hd : T.det ≠ 0) {n : ℤ} (hn : n ≠ 0) :
    ∃ u : Col, let v := T.adjugate *ᵥ u
               v ≠ 0 ∧ |N n ⟨v 0,v 1,v 2⟩| ≤ 4*|n| * T.det^2 := by
  have he : T.adjugate.det = T.det^2 := by rw [det_adjugate]; rfl
  have h0 : T.adjugate.det ≠ 0 := by rw [he]; exact pow_ne_zero _ hd
  obtain ⟨u,hu,ha,hb,hc⟩ := weighted_box h0 (Int.natAbs_pos.mpr hn)
  let v := T.adjugate *ᵥ u
  have e : (T.adjugate.det.natAbs:ℤ) = T.det^2 := by
    rw [Int.natCast_natAbs, he, abs_of_nonneg (sq_nonneg _)]
  have h0' : |v 0|^3 ≤ |n| * T.det^2 := by
    have h := Int.ofNat_le.mpr ha
    simpa only [Int.natCast_pow, Int.natCast_mul, e, Int.natCast_natAbs, v] using h
  have h1' : |v 1|^3 ≤ T.det^2 := by
    have h := Int.ofNat_le.mpr hb
    simpa only [Int.natCast_pow, e, Int.natCast_natAbs, v] using h
  have h2' : |n| * |v 2|^3 ≤ T.det^2 := by
    have h := Int.ofNat_le.mpr hc
    simpa only [Int.natCast_mul, Int.natCast_pow, e, Int.natCast_natAbs, v] using h
  refine ⟨u,hu,?_⟩
  rw [mul_assoc]
  apply cubic_bound (by positivity) h0'
  · gcongr
  · rw [sq, mul_assoc]
    gcongr

end ThreeCubesResearch.Spin
