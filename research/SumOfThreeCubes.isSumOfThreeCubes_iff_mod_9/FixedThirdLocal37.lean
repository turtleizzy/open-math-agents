import ResidualPadic
import FixedThirdFamily

/-! A specific primitive cancellation of 37 with fixed third coordinate can
attain 114 over every p-adic integer ring. The scaled first two coordinates
are chosen so that the input denominator at 37 is always genuine. -/

namespace ThreeCubesResearch.FixedThirdLocal37
open ResidualPadic

abbrev coeff : ℤ := 1765570021

theorem identity (k w : ℤ) :
    (44684*k)^3+(5969*k)^3+(37*w)^3=37^3*((24260*k)^3+(-24259*k)^3+w^3) ∧
    (24260*k)^3+(-24259*k)^3+w^3=w^3+coeff*k^3 := by constructor <;> ring

theorem primitive (v : ℤ) : ¬37∣44684*(37*v+3) := by
  intro h
  have H := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 37).2 h
  push_cast at H
  rw [show (37:ZMod 37)=0 by decide,zero_mul,zero_add] at H
  exact (by decide +kernel : (44684:ZMod 37)*3≠0) H

private theorem two : Smooth coeff 114 2 := ⟨1,1,by decide +kernel⟩
private theorem five : Smooth coeff 114 5 := ⟨4,0,by decide +kernel⟩
private theorem seven : Smooth coeff 114 7 := ⟨0,3,by decide +kernel⟩
private theorem nineteen : Smooth coeff 114 19 := ⟨1,1,by decide +kernel⟩
private theorem q1 : Smooth coeff 114 1069 := ⟨194,0,by decide +kernel⟩
private theorem q2 : Smooth coeff 114 1651609 := ⟨865349,0,by decide +kernel⟩

private theorem all (p : ℕ) [Fact p.Prime] : ∃ w k : ℤ_[p], w^3+(coeff:ℤ_[p])*k^3=114 := by
  by_cases p3 : p=3
  · subst p
    obtain ⟨w,h⟩ := PairSumFibers.three_lift (114-coeff) 8 (by decide) (by decide)
    exact ⟨w,1,by push_cast at h;linear_combination h⟩
  apply lift (m:=coeff) (n:=114)
  by_cases p2 : p=2
  · subst p;exact two
  by_cases p5 : p=5
  · subst p;exact five
  by_cases p7 : p=7
  · subst p;exact seven
  by_cases p19 : p=19
  · subst p;exact nineteen
  by_cases p1 : p=1069
  · subst p;exact q1
  by_cases p0 : p=1651609
  · subst p;exact q2
  have hp : p.Prime := Fact.out
  apply regular
  · by_contra! small;interval_cases p <;> contradiction
  · rw [show (coeff:ZMod p)=(1069:ZMod p)*1651609 by norm_num [coeff]]
    exact mul_ne_zero (prime_ne_zero (by decide +kernel) p1) (prime_ne_zero (by norm_num1) p0)
  · rw [show ((114:ℤ):ZMod p)=(2:ZMod p)*3*19 by norm_num]
    exact mul_ne_zero (mul_ne_zero (prime_ne_zero (by decide) p2) (prime_ne_zero (by decide) p3))
      (prime_ne_zero (by decide) p19)

private instance prime37 : Fact (Nat.Prime 37) := ⟨by decide⟩

private theorem at37 : ∃ w : ℤ_[37], w^3+(coeff:ℤ_[37])*3^3=114 := by
  obtain ⟨w,hw⟩ := simple (p:=37) 1 (coeff*3^3-114) 6 (by decide +kernel) (by decide +kernel)
  exact ⟨w,by push_cast at hw;linear_combination hw⟩

theorem padic (p : ℕ) [Fact p.Prime] :
    ∃ w v : ℤ_[p], w^3+(coeff:ℤ_[p])*(37*v+3)^3=114 := by
  by_cases ne : p=37
  · subst p
    obtain ⟨w,hw⟩ := at37
    exact ⟨w,0,by simpa using hw⟩
  have hp : p.Prime := Fact.out
  have cop : IsCoprime (37:ℤ) (p:ℤ) := Int.isCoprime_iff_nat_coprime.2 (by
    simpa using (Nat.coprime_primes (by decide : Nat.Prime 37) hp).2 (Ne.symm ne))
  have unit : IsUnit (37:ℤ_[p]) := PadicInt.isUnit_iff.2 (PadicInt.norm_intCast_eq_one_iff.2 cop)
  obtain ⟨w,k,hw⟩ := all p
  obtain ⟨v,eq⟩ := (unit.dvd : (37:ℤ_[p])∣k-3)
  exact ⟨w,v,by rw [show 37*v+3=k by linear_combination -eq]; exact hw⟩

end ThreeCubesResearch.FixedThirdLocal37
