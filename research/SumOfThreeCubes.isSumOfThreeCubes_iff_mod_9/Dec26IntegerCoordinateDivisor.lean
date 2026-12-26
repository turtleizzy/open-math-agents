import Dec26IntegerCoordinateRank
import Mathlib.Data.Rat.Lemmas

/-! A rational point gives an integral pair exactly when its abscissa is
twelve times an integer divisor of the residual. No squarefreeness or
coprimality hypotheses are required, even at 2 and 3. -/

namespace ThreeCubesResearch.IntegerCoordinate

theorem third_square {t : ℚ} {a : ℤ} (h : 3*t^2 = a) : ∃ b : ℤ, t = b := by
  have he : t^2 = Rat.divInt a 3 := by
    rw [Rat.divInt_eq_div]
    norm_num
    linarith
  have hd := Rat.den_dvd a 3
  rw [← he, Rat.den_pow] at hd
  have hd' : t.den^2 ∣ 3 := by exact_mod_cast hd
  have hle := Nat.le_of_dvd (by decide : 0 < 3) hd'
  have hone : t.den = 1 := by
    have hp := t.den_pos
    by_contra hne
    have h2 : 2 ≤ t.den := by omega
    nlinarith
  exact ⟨t.num,((Rat.den_eq_one_iff t).mp hone).symm⟩

theorem integral_sum_norm {x y : ℚ} {s q : ℤ}
    (hs : x+y = s) (hq : x^2-x*y+y^2 = q) :
    ∃ a b : ℤ, x = a ∧ y = b := by
  have ha : 3*(x-y)^2 = ((4*q-s^2:ℤ):ℚ) := by
    push_cast
    rw [← hs, ← hq]
    ring
  obtain ⟨t,ht⟩ := third_square ha
  rw [ht] at ha
  have hi : 3*t^2 = 4*q-s^2 := by exact_mod_cast ha
  obtain ⟨r,hr⟩ := Int.two_dvd_mul_add_one s
  obtain ⟨w,hw⟩ := Int.two_dvd_mul_add_one t
  have hav : 2 ∣ s+t := by
    refine ⟨r+w-2*q+t^2,?_⟩
    linear_combination hr + hw - hi
  obtain ⟨a,ha'⟩ := hav
  have hc : (s:ℚ) + t = 2*a := by exact_mod_cast ha'
  refine ⟨a,s-a,?_,?_⟩ <;> push_cast <;> linarith

theorem norm {d X Y : ℚ} (hd : d ≠ 0) (h : (curve d).Equation X Y) :
    (pair d X Y).1^2 - (pair d X Y).1*(pair d X Y).2 + (pair d X Y).2^2 = X/12 := by
  have hX := abscissa hd h
  simp only [pair]
  field_simp
  linear_combination 36*(eqn.mp h)

theorem integral_iff {D : ℤ} (hD : D ≠ 0) {X Y : ℚ} (h : (curve D).Equation X Y) :
    (∃ a b : ℤ, pair D X Y = ((a:ℚ),(b:ℚ))) ↔
      ∃ q : ℤ, q ∣ D ∧ X = 12*q := by
  have hd : (D:ℚ) ≠ 0 := by exact_mod_cast hD
  have hn := norm hd h
  have hc := sum_cubes hd h
  constructor
  · rintro ⟨a,b,he⟩
    rw [he] at hn hc
    simp only at hn hc
    refine ⟨a^2-a*b+b^2, ⟨a+b,?_⟩,?_⟩
    · have hab : a^3+b^3 = D := by exact_mod_cast hc
      rw [← hab]
      ring
    · push_cast
      linarith
  · rintro ⟨q,⟨s,hqs⟩,hx⟩
    have hq : (q:ℚ) ≠ 0 := by
      intro he
      have hz : q = 0 := by exact_mod_cast he
      exact hD (by simp [hqs,hz])
    have hmul : (D:ℚ) = q*s := by exact_mod_cast hqs
    rw [show X/12 = (q:ℚ) by rw [hx]; ring] at hn
    have hs : (pair D X Y).1 + (pair D X Y).2 = s := by
      apply mul_left_cancel₀ hq
      rw [← hmul, ← hn]
      apply Eq.trans _ hc
      ring
    obtain ⟨a,b,ha,hb⟩ := integral_sum_norm hs hn
    exact ⟨a,b,Prod.ext ha hb⟩

/-- The finite abscissa set really captures all integral pairs in both directions. -/
theorem exists_iff_divisor {D : ℤ} (hD : D ≠ 0) :
    (∃ a b : ℤ, a^3 + b^3 = D) ↔
      ∃ q : ℤ, q ∣ D ∧ ∃ Y : ℚ, (curve D).Equation (12*q) Y := by
  constructor
  · rintro ⟨a,b,rfl⟩
    refine ⟨a^2-a*b+b^2, ⟨a+b,by ring⟩, 36*((a:ℚ)^2-a*b+b^2)*(a-b), eqn.mpr ?_⟩
    push_cast
    ring
  · rintro ⟨q,hq,Y,h⟩
    obtain ⟨a,b,he⟩ := (integral_iff hD h).mpr ⟨q,hq,rfl⟩
    have hc := sum_cubes (by exact_mod_cast hD) h
    rw [he] at hc
    simp only at hc
    exact ⟨a,b,by exact_mod_cast hc⟩

end ThreeCubesResearch.IntegerCoordinate
