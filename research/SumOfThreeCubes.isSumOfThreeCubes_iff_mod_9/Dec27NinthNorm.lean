import Dec27NinthPrime

/-! An Eisenstein norm that forces primitive ninth roots at every denominator prime. -/
namespace ThreeCubesResearch.Ninth
open SumOfThreeCubes

variable {n d x y z : ℤ}

def left (x _y z : ℤ) := x^3-z^3
def right (x y z : ℤ) := y^3-z^3-3*x*y*z

def cyclo (x y z : ℤ) := left x y z^2-left x y z*right x y z+right x y z^2

theorem identity (x y z : ℤ) :
    cyclo x y z=(x^3+y^3+z^3)^2+3*gap x y z*(gap x y z^2-(x^3+y^3+z^3)*y) := by
  unfold cyclo left right gap
  ring

theorem Source.relation (h : Source n d x y z) :
    cyclo x y z = (n*d^3)^2+3*gap x y z*(gap x y z^2-n*d^3*y) := by
  rw [identity,h.level]

theorem Source.low (h : Source n d x y z) (g : d^2 ∣ cyclo x y z) :
    d^2 ∣ 3*gap x y z^3 := by
  obtain ⟨t,ht⟩ := g
  exact ⟨t-n^2*d^4+3*gap x y z*n*d*y,by linear_combination ht-h.relation⟩

theorem Source.constraint (h : Source n d x y z) (g : d^2 ∣ cyclo x y z)
    {p : ℕ} (hp : p.Prime) (hd : (p:ℤ)∣d) : (p:ℤ) ∣ gap x y z := by
  have a := dvd_trans (pow_dvd_pow_of_dvd hd _) (h.low g)
  apply (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (n:=3)
  by_cases ep : p=3
  · subst p
    rw [pow_two] at a
    exact (mul_dvd_mul_iff_left (by decide : (3:ℤ) ≠ 0)).mp a
  have pn : ¬ (p:ℤ) ∣ 3 := by
    intro dv
    exact ep ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (by exact_mod_cast dv))
  exact ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd
    (dvd_trans (dvd_pow_self _ (by decide : 2≠0)) a)).resolve_left pn

theorem Source.cyclo_primes (h : Source n d x y z) (g : d^2 ∣ cyclo x y z)
    {p : ℕ} (hp : p.Prime) (hd : (p:ℤ)∣d) : p%9=1 :=
  h.at_prime hp hd (h.constraint g hp hd)

#print axioms Source.cyclo_primes

end ThreeCubesResearch.Ninth
