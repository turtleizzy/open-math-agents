import Dec30QCSolidLift

/-! The full conjecture is equivalent to the primitive two-divisor test, for any desired twist avoidance. -/
namespace ThreeCubesResearch.QC

namespace Flag.Solid
open EisensteinResidual QuadraticAlgebra FX.Unitary

open SumOfThreeCubes

def Reduced (n : ℤ) : Prop :=
  ¬∃ (p : ℕ) (r : ℤ), p.Prime ∧ n=(p:ℤ)^3*r ∧ ¬(r ≡ 4 [ZMOD 9] ∨ r ≡ 5 [ZMOD 9])

def Found (n m : ℤ) : Prop := ∃ (d : Key) (L e : ℤ), Test n m d L e

theorem represents {n m : ℤ} (h : Found n m) : IsSumOfThreeCubes n := by
  obtain ⟨_,_,_,t⟩ := h
  obtain ⟨x,y,z,eq,_⟩ := t.recovers
  exact ⟨x,y,z,eq.symm⟩

theorem primitive {n x y z : ℤ} (hr : Reduced n) (he : x^3+y^3+z^3=n) :
    Primitive x y z := by
  rintro p hp ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩⟩
  exact hr ⟨p,a^3+b^3+c^3,hp,by linear_combination -he,
    mod_9_of_isSumOfThreeCubes _ ⟨a,b,c,rfl⟩⟩

theorem found_iff {n m : ℤ} (hr : Reduced n) (hn : ¬∃ c : ℤ, c^3=n)
    (hm : 0 < m) (hm₁ : 30 ∣ m) :
    IsSumOfThreeCubes n ↔ Found n m := by
  refine ⟨?_,represents⟩
  rintro ⟨x,y,z,eq⟩
  have usePair {a b c : ℤ} (he : a^3+b^3+c^3=n) (hu : ¬3 ∣ b+c) : Found n m := by
    obtain ⟨d,L,h,_⟩ := lift hn hm hm₁ (primitive hr he) he hu
    exact ⟨d,L,b+c,h⟩
  by_cases h : 3 ∣ y+z
  · by_cases j : 3 ∣ x+z
    · by_cases k : 3 ∣ x+y
      · exact (primitive hr eq.symm 3 (by decide) ⟨by omega,by omega,by omega⟩).elim
      · exact usePair (a:=z) (by linear_combination -eq) k
    · exact usePair (a:=y) (by linear_combination -eq) j
  · exact usePair eq.symm h

private theorem descend
    (f : ∀ n : ℤ, ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) → Reduced n →
      (¬∃ c : ℤ, c^3=n) → ∃ m : ℤ, Found n m)
    (n : ℤ) (ha : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) :
    IsSumOfThreeCubes n := by
  by_cases hc : ∃ c : ℤ, c^3=n
  · obtain ⟨c,rfl⟩ := hc
    exact ⟨c,0,0,by simp⟩
  by_cases hr : Reduced n
  · obtain ⟨_,t⟩ := f n ha hr hc
    exact represents t
  have nz : n ≠ 0 := fun h => hc ⟨0,by rw [h]; decide⟩
  obtain ⟨p,r,hp,e,u⟩ := not_not.mp hr
  obtain ⟨x,y,z,eq⟩ := descend f r u
  exact ⟨(p:ℤ)*x,(p:ℤ)*y,(p:ℤ)*z,by linear_combination e+(p:ℤ)^3*eq⟩
termination_by n.natAbs
decreasing_by
  have a : r ≠ 0 := fun h => nz (by rw [e,h,mul_zero])
  have b : 1 < p^3 := one_lt_pow₀ hp.one_lt (by decide)
  rw [e,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
  simpa using Nat.mul_lt_mul_of_pos_right b (Int.natAbs_pos.mpr a)

theorem solid_iff {m : ℤ} (hm : 0 < m) (hm₁ : 30 ∣ m) :
    (∀ n : ℤ, IsSumOfThreeCubes n ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) ↔
    ∀ n : ℤ, ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) → Reduced n →
      (¬∃ c : ℤ, c^3=n) → Found n m := by
  exact ⟨fun f n ha hr hn => (found_iff hr hn hm hm₁).mp ((f n).mpr ha),
    fun f n => ⟨mod_9_of_isSumOfThreeCubes n,
      descend (fun r u v w => ⟨m,f r u v w⟩) n⟩⟩

theorem uniform_iff :
    (∀ n : ℤ, IsSumOfThreeCubes n ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) ↔
    ∀ n : ℤ, ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) → Reduced n →
      (¬∃ c : ℤ, c^3=n) → ∀ m : ℤ, 0 < m → 30 ∣ m → Found n m := by
  exact ⟨fun f n ha hr hn _ hm hv => (solid_iff hm hv).mp f n ha hr hn,
    fun f => (solid_iff (by decide : (0:ℤ) < 30) dvd_rfl).mpr
      (fun n ha hr hn => f n ha hr hn 30 (by decide) dvd_rfl)⟩

#print axioms represents
#print axioms found_iff
#print axioms solid_iff
#print axioms uniform_iff

end Flag.Solid

end ThreeCubesResearch.QC
