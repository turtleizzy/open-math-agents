import Dec27NinthNorm
import Dec26GUProduct

/-! Integrality of the full norm forces the square of the quadratic gap to contain three denominator powers. -/
namespace ThreeCubesResearch.Ninth
open SumOfThreeCubes

variable {n d x y z : ℤ}

theorem monic {a b q X : ℤ} (hq : q≠0)
    (e : X^2=a*q*X+b*q^2) : q ∣ X := by
  have hq' : (q:ℚ)≠0 := by exact_mod_cast hq
  have ec : (X:ℚ)^2=a*q*X+b*q^2 := by exact_mod_cast e
  have eq : ((X:ℚ)/q)^2=a*((X:ℚ)/q)+b := by
    field_simp
    linear_combination ec
  obtain ⟨r,hr⟩ := Dec26GU.rat_root (x:=(X:ℚ)/q) (s:=a^2+b) (b:=a*b) (by
    push_cast
    linear_combination ((X:ℚ)/q+a)*eq)
  exact ⟨r,by rw [mul_comm];exact_mod_cast ((eq_div_iff hq').mp hr).symm⟩

theorem Source.three (h : Source n d x y z) (g : d^6 ∣ cyclo x y z) :
    IsCoprime 3 d := by
  apply Int.prime_three.coprime_iff_not_dvd.mpr
  intro hd
  have l := h.cyclo_primes (dvd_trans (pow_dvd_pow _ (by decide : 2≤6)) g) Nat.prime_three hd
  exact (by decide : (3:ℕ)%9≠1) l

theorem Source.reduce (h : Source n d x y z) (g : d^6 ∣ cyclo x y z) :
    d^6 ∣ gap x y z*(gap x y z^2-n*d^3*y) := by
  apply (h.three g).symm.pow_left.dvd_of_dvd_mul_left
  obtain ⟨k,hk⟩ := g
  exact ⟨k-n^2,by linear_combination hk-h.relation⟩

theorem Source.depth (h : Source n d x y z) (g : d^6 ∣ cyclo x y z) :
    d^3 ∣ gap x y z^2 := by
  obtain ⟨k,hk⟩ := h.reduce g
  exact monic (a:=n*y) (b:=gap x y z*k) (pow_ne_zero 3 h.pos.ne')
    (by linear_combination gap x y z*hk)

theorem Source.first (h : Source n d x y z) (g : d^6 ∣ cyclo x y z) :
    d ∣ gap x y z := by
  apply (Int.pow_dvd_pow_iff (by decide : 2≠0)).mp
  exact dvd_trans (pow_dvd_pow _ (by decide : 2≤3)) (h.depth g)

#print axioms Source.depth
#print axioms Source.first

end ThreeCubesResearch.Ninth
