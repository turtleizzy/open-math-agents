import Dec29QuadLiftUniversal

/-! Bounds for products of a freely growing coprime part and an arbitrary second factor. -/
namespace ThreeCubesResearch.QuadLift

open Stride (Vec cube)

variable {n D C : ℤ} {A : Vec} {T : ℕ → Vec}

theorem Family.bound (u : Family n D A C T) {m r : ℕ}
    (c : IsCoprime D (m:ℤ)) (e : 0< m) (y : 0< r) :
    Box (C*((m*r:ℕ):ℤ)*r.sqrt) (T (m*r)) := by
  obtain ⟨g,B,t,l,_,_,_,b⟩ := u.data (m*r) (Nat.mul_pos e y)
  have r0 : B∣r := by
    apply Int.natCast_dvd_natCast.mp
    apply (l.bcop c).dvd_of_dvd_mul_left
    rw [← Nat.cast_mul,←l.int_eq]
    exact dvd_mul_left _ _
  have x := u.pos
  intro i
  apply (b i).trans
  exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (Nat.sqrt_le_sqrt (Nat.le_of_dvd y r0)))
    (by positivity)

theorem Family.four (u : Family n D A C T) {m r : ℕ}
    (c : IsCoprime D (m:ℤ)) (e : 0< m) (y : 0< r) (l : r≤ m) (i : Fin 3) :
    |T (m*r) i|^4 ≤ C^4*((m*r:ℕ):ℤ)^5 := by
  have t : r.sqrt^4≤ m*r := by
    have k := Nat.sqrt_le' r
    simpa [←pow_add] using Nat.mul_le_mul (k.trans l) k
  apply (pow_le_pow_left₀ (abs_nonneg _) (u.bound c e y i) 4).trans
  rw [mul_pow,mul_pow,pow_succ ((m*r:ℕ):ℤ) 4,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast t) (by positivity)

#print axioms Family.bound
#print axioms Family.four

end ThreeCubesResearch.QuadLift
