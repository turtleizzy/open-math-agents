import Dec30VTDetect

/-! On a fixed conic, test A and B separately.
Each support squared divides the corresponding entry times the slope product. -/
namespace ThreeCubesResearch.VT.Slope

open WT NX.Toric Finset

set_option maxHeartbeats 1800000

variable {n A B C D u v : ℤ} {p : ℕ}

theorem one_prime (pr : Primitive A B C) (e : v^3*A*B=u^3*C^2)
    (h : p.Prime) (d : (p:ℤ)∣A) : (p:ℤ)^2 ∣ u*v*A := by
  have a : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using h)
  by_cases i : (p:ℤ)∣u*v
  · rw [sq];exact mul_dvd_mul i d
  have un : ¬(p:ℤ)∣u := fun e => i (dvd_mul_of_dvd_left e _)
  have vn : ¬(p:ℤ)∣v := fun e => i (dvd_mul_of_dvd_right e _)
  have j : (p:ℤ)∣u^3*C^2 := by rw [←e];exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d _) _
  have c := a.dvd_of_dvd_pow ((a.dvd_or_dvd j).resolve_left (mt a.dvd_of_dvd_pow un))
  have b : ¬(p:ℤ)∣B := by
    intro y
    obtain ⟨i,j,k,t⟩ := pr
    apply a.not_dvd_one
    rw [←t]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right d _) (dvd_mul_of_dvd_right y _))
      (dvd_mul_of_dvd_right c _)
  have z : IsCoprime (p:ℤ) (v^3*B) :=
    ((a.coprime_iff_not_dvd.mpr vn).pow_right).mul_right (a.coprime_iff_not_dvd.mpr b)
  have k : (p:ℤ)^2 ∣ A*(v^3*B) := by
    rw [show A*(v^3*B)=u^3*C^2 by linear_combination e]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd c _) _
  exact dvd_mul_of_dvd_right (z.pow_left.dvd_of_dvd_mul_right k) _

theorem divided (pr : Primitive A B C) (e : v^3*A*B=u^3*C^2) :
    (volume A)^2 ∣ (u*v*A).natAbs := by
  have h : (volume A:ℤ)^2 ∣ u*v*A := by
    rw [volume,Nat.cast_prod,←prod_pow]
    apply prod_dvd_of_coprime
    · intro i a j b k
      have m := Nat.prime_of_mem_primeFactors (mem_filter.mp a).1
      have l := Nat.prime_of_mem_primeFactors (mem_filter.mp b).1
      exact ((Nat.coprime_primes m l).mpr k).isCoprime.pow_left.pow_right
    intro p i
    obtain ⟨l,x,_⟩ := Nat.mem_primeFactors.mp (mem_filter.mp i).1
    exact one_prime pr e l (Int.natAbs_dvd_natAbs.mp (by simpa using x))
  simpa using Int.natAbs_dvd_natAbs.mpr h

theorem square (g : Mixed n A B C D) (e : v^3*A*B=u^3*C^2) (a : u≠0) (b : v≠0) :
    (max (volume A) (volume B))^2 ≤ (u*v).natAbs * max A.natAbs B.natAbs := by
  obtain ⟨x,y,_⟩ := g.row.nz g.dn
  have i := Nat.le_of_dvd (Int.natAbs_pos.mpr (mul_ne_zero (mul_ne_zero a b) x))
    (divided g.pr e)
  have z : Primitive B A C := by obtain ⟨r,s,t,f⟩ := g.pr;exact ⟨s,r,t,by linear_combination f⟩
  have j := Nat.le_of_dvd (Int.natAbs_pos.mpr (mul_ne_zero (mul_ne_zero a b) y))
    (divided z (by linear_combination e : v^3*B*A=u^3*C^2))
  rw [Int.natAbs_mul] at i j
  rcases le_total (volume A) (volume B) with h|h
  · rw [max_eq_right h]
    exact j.trans (Nat.mul_le_mul_left _ (le_max_right _ _))
  rw [max_eq_left h]
  exact i.trans (Nat.mul_le_mul_left _ (le_max_left _ _))

#print axioms square

end ThreeCubesResearch.VT.Slope
