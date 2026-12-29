import Dec29OrbitFree
import CubeFreeResidual

/-! Only one divisibility is needed. Its cube-free consequences restrict the parameter. -/
namespace ThreeCubesResearch.FOrbit

open CubeFreeResidual

variable {n k H e d : ℤ}

private theorem strip (hn : CubeFree n.natAbs) (hk : k≠0)
    (h : k^3∣n*d^3) : k∣d := by
  have u := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_pow] at u
  apply Int.natAbs_dvd_natAbs.mp
  obtain ⟨a,b,c,i,j⟩ := Nat.exists_coprime k.natAbs d.natAbs
  have g := Nat.gcd_pos_of_pos_left d.natAbs (Int.natAbs_pos.mpr hk)
  generalize hQ : k.natAbs.gcd d.natAbs = Q at i j g
  rw [i,j,mul_pow,mul_pow,←mul_assoc] at u
  have v := (c.pow 3 3).dvd_of_dvd_mul_right
    ((mul_dvd_mul_iff_right (pow_ne_zero 3 g.ne')).mp u)
  have e : a=1 := by
    by_contra bad
    obtain ⟨p,hp,pa⟩ := Nat.exists_prime_and_dvd bad
    exact hn p hp ((pow_dvd_pow_of_dvd pa 3).trans v)
  rw [i,j,e,one_mul]
  exact dvd_mul_left ..

theorem scaled_one (hk : k≠0) (h : 9*k^3∣H*(H-2*e)^3) :
    SumOfThreeCubes.IsSumOfThreeCubes (k^3+e*H*(H-e)) := by
  obtain ⟨p,hp⟩ := h
  have hq : 3*k^2∣H*(H-2*e)^2 := by
    apply (Int.pow_dvd_pow_iff (n:=3) (by decide)).mp
    refine ⟨3*H*p^2,?_⟩
    calc
      _ = H*(H*(H-2*e)^3)^2 := by ring
      _ = _ := by rw [hp];ring
  obtain ⟨q,hq⟩ := hq
  exact ⟨_,_,_,scaled k H e p q hk hp hq⟩

theorem no_fraction (hn : CubeFree n.natAbs) (hk : k≠0)
    (base : n=k^3+e*H*(H-e)) (h : 9*k^3∣H*(H-2*e)^3) :
    ∃ j : ℤ, H=2*e+k*j ∧ 9∣H*j^3 := by
  have u : k^3∣n*(H-2*e)^3 := by
    rw [base,add_mul,show e*H*(H-e)*(H-2*e)^3=e*(H-e)*(H*(H-2*e)^3) by ring]
    exact dvd_add (dvd_mul_right ..)
      (dvd_mul_of_dvd_right ((dvd_mul_left ..).trans h) _)
  obtain ⟨j,hj⟩ := strip hn hk u
  refine ⟨j,by omega,?_⟩
  rw [hj,mul_pow,show H*(k^3*j^3)=H*j^3*k^3 by ring] at h
  exact (mul_dvd_mul_iff_right (pow_ne_zero 3 hk)).mp h

#print axioms scaled_one
#print axioms no_fraction

end ThreeCubesResearch.FOrbit
