import Dec30NXSixTable

/-! A coprime norm pair supplies unit entries, and cube roots of units follow from Euler's theorem. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric.Six

variable {w x y : ℤ}

theorem every_unit (h : ¬3∣w.natAbs.totient) (i : IsCoprime x w) :
    ∃ r : ℤ, w∣x-r^3 ∧ IsCoprime r w := by
  have e : IsUnit (x:ZMod w.natAbs) := by
    have g := (ZMod.isUnit_iff_coprime _ _).mpr (Int.isCoprime_iff_nat_coprime.mp i)
    rw [← Int.cast_natCast,Int.natCast_natAbs] at g
    rcases le_or_gt 0 x with l|l
    · rwa [abs_of_nonneg l] at g
    simpa [abs_of_neg l] using g
  obtain ⟨m,k,t⟩ : ∃ m k : ℕ, m*3=1+w.natAbs.totient*k := by
    by_cases v : w.natAbs.totient%3=1
    · exact ⟨(2*w.natAbs.totient+1)/3,2,by omega⟩
    exact ⟨(w.natAbs.totient+1)/3,1,by omega⟩
  refine ⟨x^m,?_,i.pow_left⟩
  rw [← Int.modEq_iff_dvd,← Int.modEq_natAbs,← ZMod.intCast_eq_intCast_iff]
  push_cast
  obtain ⟨a,g⟩ := e
  have b := congrArg Units.val (ZMod.pow_totient a)
  simp only [Units.val_pow_eq_pow_val,Units.val_one] at b
  rw [←g,←pow_mul,t,pow_add,pow_mul,b,one_pow,mul_one,pow_one]

theorem Pair.coprime (p : Pair w x y) (t : w%2=1) :
    IsCoprime (A x y) w ∧ IsCoprime (B y) w ∧ IsCoprime (C x y) w := by
  let f := x+2*y
  have i : IsCoprime f y := by
    obtain ⟨a,b,k⟩ := p.p
    exact ⟨a,b-2*a,by unfold f;linear_combination k⟩
  have d : IsCoprime 2 w := ⟨-(w/2),1,by omega⟩
  have e : f^2-4*f*y-2*y^2=3*w := by
    have h := p.e
    unfold N at h
    unfold f
    linear_combination h
  have m : IsCoprime f w := by
    obtain ⟨a,b,k⟩ := i.pow_right (n:=2)
    obtain ⟨u,v,r⟩ := d
    exact ⟨u*(2*a+b*(f-4*y)),v-3*b*u,by linear_combination r+2*u*k+u*b*e⟩
  have n : IsCoprime y w := by
    obtain ⟨a,b,k⟩ := i.pow_left (m:=2)
    exact ⟨b+a*(4*f+2*y),3*a,by linear_combination k-a*e⟩
  have k : IsCoprime 4 w := by simpa using d.pow_left (m:=2)
  exact ⟨m.pow_left,d.neg_left.mul_left n.pow_left,(k.neg_left.mul_left m).mul_left n⟩

#print axioms every_unit
#print axioms Pair.coprime
end Toric.Six

end ThreeCubesResearch.NX
