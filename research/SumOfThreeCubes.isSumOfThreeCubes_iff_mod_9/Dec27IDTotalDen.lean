import Mathlib
import RyleySquareDenominator
import MonicLineCubicFields

/-! At integer cube level, any two complements determine the exact common denominator.
Scaling those complements by opposite integers on the appropriate plane removes the
full gcd from the denominator, including powers at the small primes. -/
namespace ThreeCubesResearch.ID.TotalDen

open RyleySquareDenominator MonicLineCubicFields

theorem single (q : ℚ) (m : ℕ) :
    q.den ∣ m ↔ ∃ a : ℤ, (m:ℚ)*q=a := by
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨q.num*k,by push_cast; rw [mul_right_comm,Rat.den_mul_eq_num]⟩
  · rintro ⟨a,ha⟩
    by_cases hm : m=0
    · simp [hm]
    have he : Rat.divInt a (m:ℤ) = q := by
      rw [Rat.divInt_eq_div, div_eq_iff (by exact_mod_cast hm : ((m:ℤ):ℚ)≠0)]
      push_cast
      rw [←ha,mul_comm]
    have h := Rat.den_dvd a (m:ℤ)
    rw [he,Int.natCast_dvd_natCast] at h
    exact h

theorem denominator (x y z : ℚ) (m : ℕ) :
    commonDen x y z ∣ m ↔ Clears (m:ℤ) x y z := by
  simp only [commonDen,Nat.lcm_dvd_iff,single,Clears,Int.cast_natCast]
  grind

variable {x y z : ℚ} {n : ℤ}

theorem complements (he : x^3+y^3+z^3=n) (m : ℕ) :
    commonDen x y z ∣ m ↔
    ∃ a b : ℤ, (m:ℚ)*(y+z)=a ∧ (m:ℚ)*(x+z)=b := by
  rw [denominator]
  simp only [Clears,Int.cast_natCast]
  constructor
  · rintro ⟨u,v,w,hu,hv,hw⟩
    exact ⟨v+w,u+w,by push_cast; linear_combination hv+hw,
      by push_cast; linear_combination hu+hw⟩
  · rintro ⟨a,b,ha,hb⟩
    let s := (m:ℚ)*(x+y+z)
    have hl : level (a:ℚ) b s= ((m:ℤ)^3*n:ℤ) := by
      dsimp [s]
      push_cast
      rw [←ha,←hb]
      unfold level
      linear_combination (m:ℚ)^3 * he
    obtain ⟨t,ht,_⟩ := rational_root_integer _ _ _ _ hl
    dsimp [s] at ht
    exact ⟨t-a,t-b,a+b-t,by push_cast; linear_combination ht-ha,
      by push_cast; linear_combination ht-hb,by push_cast; linear_combination ha+hb-ht⟩

theorem two_lcm (he : x^3+y^3+z^3=n) :
    commonDen x y z = (y+z).den.lcm (x+z).den := by
  have h (m : ℕ) : commonDen x y z ∣ m ↔ (y+z).den.lcm (x+z).den ∣ m := by
    rw [complements he,Nat.lcm_dvd_iff,single,single]
    grind
  exact Nat.dvd_antisymm ((h _).mpr dvd_rfl) ((h _).mp dvd_rfl)

theorem gcd_clear (m d k : ℕ) (hm : 0 < m) :
    m / m.gcd d ∣ k ↔ m ∣ d*k := by
  have hg := Nat.gcd_pos_of_pos_left d hm
  have hh := Nat.coprime_div_gcd_div_gcd hg
  constructor
  · intro h
    rw [Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left ..) hg] at h
    exact dvd_trans h (mul_dvd_mul (Nat.gcd_dvd_right ..) dvd_rfl)
  · intro h
    apply hh.dvd_of_dvd_mul_left
    rw [Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left ..) hg,←mul_assoc,
      Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]
    exact h

theorem exact_denominator {a b c : ℚ} (d : ℕ)
    (he : x^3+y^3+z^3=n) (hq : a^3+b^3+c^3=n)
    (h1 : b+c=(d:ℚ)*(y+z)) (h2 : a+c=-(d:ℚ)*(x+z)) :
    commonDen a b c = commonDen x y z / (commonDen x y z).gcd d := by
  have hm : 0<commonDen x y z :=
    Nat.lcm_pos x.den_pos (Nat.lcm_pos y.den_pos z.den_pos)
  have h (k : ℕ) : commonDen a b c ∣ k ↔
      commonDen x y z / (commonDen x y z).gcd d ∣ k := by
    rw [gcd_clear _ _ _ hm,complements he,complements hq,h1,h2]
    push_cast
    constructor <;> rintro ⟨r,s,hr,hs⟩ <;>
      exact ⟨r,-s,by linear_combination hr,by push_cast; linear_combination -hs⟩
  exact Nat.dvd_antisymm ((h _).mpr dvd_rfl) ((h _).mp dvd_rfl)

#print axioms complements
#print axioms two_lcm
#print axioms exact_denominator

end ThreeCubesResearch.ID.TotalDen
