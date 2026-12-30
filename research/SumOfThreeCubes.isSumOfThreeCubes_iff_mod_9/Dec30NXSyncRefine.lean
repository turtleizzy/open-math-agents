import Dec30NXSyncInverse

/-! Choosing a representative with no excess valuation at primes of the local modulus. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Sync

variable {m a b : ℤ} {T : Eis}

theorem trim (h : m≠0) (a : ℤ) :
    ∃ d u : ℤ, a ≡ d*u [ZMOD m] ∧ d∣m ∧ IsCoprime u m := by
  let d := (Int.gcd a m:ℤ)
  have nd : d≠0 := by dsimp [d]; exact_mod_cast Int.gcd_ne_zero_right (a:=a) h
  obtain ⟨x,l⟩ := (show d∣a from Int.gcd_dvd_left _ _)
  obtain ⟨y,r⟩ := (show d∣m from Int.gcd_dvd_right _ _)
  have ny : y≠0 := right_ne_zero_of_mul (r ▸ h)
  have c : IsCoprime x y := by
    refine ⟨Int.gcdA a m,Int.gcdB a m,mul_left_cancel₀ nd ?_⟩
    calc
      d*(a.gcdA m*x+a.gcdB m*y) = d*x*a.gcdA m+d*y*a.gcdB m := by ring
      _ = d*1 := by rw [←l,←r,←Int.gcd_eq_gcd_ab,mul_one]
  obtain ⟨u,g,_,w⟩ := steer h ny x
  refine ⟨d,u,?_,⟨y,r⟩,?_⟩
  · obtain ⟨v,t⟩ := g.dvd
    rw [l,r]
    exact Int.modEq_iff_dvd.mpr ⟨v,by linear_combination d*t⟩
  by_contra t
  obtain ⟨p,hp,f,i⟩ := DyadicNorm.common_prime t
  have z := Nat.prime_iff_prime_int.mp hp
  have j := z.coprime_iff_not_dvd.mp (restrict (cop_transfer g c) f (dvd_refl _))
  exact z.not_isUnit (isUnit_of_dvd_one ((w p hp j i).dvd_iff.mpr f))

theorem norm_refine (h : IsCoprime T.norm m) (f : T.norm ≡ a [ZMOD m]) (k : ℕ) :
    ∃ U : Eis, EqE m T U ∧ U.norm ≡ a [ZMOD m^k] := by
  obtain ⟨v,e⟩ := f.symm.dvd
  obtain ⟨r,s,w⟩ := h
  have l : IsCoprime (2*(m*T.norm)*(r*v)+ -T.norm) m :=
    ⟨-r,s+2*T.norm*(r*v)*r,by linear_combination w⟩
  have t : m∣(m*T.norm)*(r*v)^2+ -T.norm*(r*v)+v :=
    ⟨T.norm*(r*v)^2+s*v,by linear_combination -v*w⟩
  obtain ⟨y,_,q,j⟩ := quad t l k
  let Y : Eis := ⟨1,m*y⟩
  have b : EqE m 1 Y := ⟨Int.ModEq.refl _,(Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm⟩
  refine ⟨T*Y,by simpa using b.mul_left T,?_⟩
  rw [map_mul,norm_formula Y]
  dsimp [Y]
  exact (Int.modEq_iff_dvd.mpr ⟨m*q,by linear_combination e + m*j⟩).symm

#print axioms trim
#print axioms norm_refine

end Sync

end ThreeCubesResearch.NX
