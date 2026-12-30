import Dec30NXSolidResidue

/-! The three-adic unit cases and the remaining scalar correction. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne

set_option maxHeartbeats 2000000

namespace Solid

variable {n x : ℤ} {k : ℕ}

theorem at_sign (h : n%9=1 ∨ n%9=8) : Toric.Local 3 n := by
  rcases h with h|h
  · exact Toric.three (by omega)
  simpa using (Toric.three (x:=-n) (by omega)).neg

theorem unit_three_line (x : ℤ) : ¬3∣(line x).norm := by rw [line_formula];omega

theorem first_three (h : n%9=0 ∨ n%9=2) (w : k≠0) : Seed n (3^k) :=
  seed_one Int.prime_three (at_sign (by omega)) (by omega) w

theorem second_three (h : n%9=1) (k : ℕ) : Seed n (3^k) := by
  obtain ⟨a,e⟩ : 3∣1+9^3-n := by omega
  have r : (3:ℤ)∣1*0^2+(-1)*0+a := by omega
  have s : IsCoprime ((2:ℤ)*1*0+ -1) 3 := ⟨-1,0,by ring⟩
  obtain ⟨x,_,t,f⟩ := quad r s k
  have c := (Int.prime_three.coprime_iff_not_dvd.mpr (show ¬3∣n by omega)).symm
  apply from_image (x:=x) (z:=9) Int.prime_three k (by decide)
    (pow_not (unit_three_line x) (by decide))
  · rw [line_formula]
    exact Int.modEq_iff_dvd.mpr ⟨-3*t,by linear_combination -e-3*f⟩
  exact image_power (at_sign (.inl h)) c _ _

theorem unit_scale (h : n%9=6) (s : ℤ) (k : ℕ) :
    ∃ c : ℤ, 4*(c^3*(1+n)) ≡ 1-9*s [ZMOD 3^k] := by
  obtain ⟨a,u⟩ := at_root (Toric.three (x:=4*(1+n)) (by omega)) k
  obtain ⟨b,v⟩ := at_root (Toric.three (x:=1-9*s) (by omega)) k
  have f := (Int.prime_three.coprime_iff_not_dvd.mpr (show ¬3∣4*(1+n) by omega)).symm
  obtain ⟨r,j⟩ := inverse (cop_root u f)
  refine ⟨b*r,?_⟩
  rw [show 4*((b*r)^3*(1+n))=(4*(1+n)*r^3)*b^3 by ring]
  have m := (u.symm.mul_right (r^3))
  rw [←mul_pow] at m
  simpa using (m.trans (j.pow 3)).mul v

#print axioms first_three
#print axioms second_three
#print axioms unit_scale

end Solid

end ThreeCubesResearch.NX
