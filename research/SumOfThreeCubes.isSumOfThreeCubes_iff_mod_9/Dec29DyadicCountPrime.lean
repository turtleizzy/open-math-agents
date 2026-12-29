import Dec29DyadicCountUniform

/-! Exactly the denominator primes fail the mixed-modulus count test for the constructed family. -/
namespace ThreeCubesResearch.DyadicCount

open Stride Block
open QuadLift (Family Good)

variable {n D C : ℤ} {A : Vec} {T : ℕ → Vec} {p : ℕ}

theorem nonzero (g : Good n D A) (i : Fin 3) : coeff A i≠0 := by
  have z : n≠0 := fun e => g.not_dvd g.unit (e.symm ▸ dvd_zero _)
  have d : D≠0 := by have := g.big;omega
  have c : cube A≠0 := by rw [g.level];exact mul_ne_zero z (pow_ne_zero 3 d)
  have v (j : Fin 3) : cube A-A j^3≠0 := by
    intro e
    apply g.not_dvd (g.units j).pow_right (x:=A j^3)
    rw [←sub_eq_zero.mp e,g.level]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 3≠0)) _
  exact mul_ne_zero (mul_ne_zero c (v _)) (v _)

theorem many_coprime (f : Family n D A C T) (g : Good n D A)
    (hp : p.Prime) (c : IsCoprime D (p:ℤ)) : Many T p := by
  have k := f.pos
  apply many_of_bound hp (Int.natAbs_pos.mpr k.ne')
  intro h j i
  have d : IsCoprime D (↑(2^j*p^h:ℕ):ℤ) := by
    push_cast
    exact g.two.pow_right.mul_right c.pow_right
  have v := f.bound d (Nat.mul_pos (by positivity) (pow_pos hp.pos _)) Nat.one_pos i
  simpa [abs_of_pos k,mul_comm] using v

theorem exact_primes (f : Family n D A C T) (g : Good n D A) (hp : p.Prime) (o : Odd p) :
    Many T p ↔ ¬ p∣D.natAbs := by
  constructor
  · intro u pd
    have r : Row n T := ⟨f.compatible,f.accurate⟩
    have q := r.same_limit (family_limit f g) hp o u 1 0 (nonzero g 0)
    rw [pow_one,pow_one] at q
    have y := (dvd_sub_left (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr pd) (T p 0))).mp q
    have z := Int.isCoprime_iff_nat_coprime.mp (g.units 0)
    exact hp.coprime_iff_not_dvd.mp (z.of_dvd_left pd) (Int.natCast_dvd.mp y)
  · intro u
    apply many_coprime f g hp
    simpa only [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast] using
      (hp.coprime_iff_not_dvd.mpr u).symm

#print axioms nonzero
#print axioms many_coprime
#print axioms exact_primes

end ThreeCubesResearch.DyadicCount
