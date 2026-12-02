import FixedTargetRationalGluing
import FiniteDenominators

/-! A single prime can be removed at a time from the minimum denominator
on a fixed surface. The polynomial curves may change after each step. -/
namespace ThreeCubesResearch.FixedTargetGcdDescent
open Polynomial SumOfThreeCubes

def Clears (D : ℕ) (f : Fin 3 → ℚ[X]) (t : ℚ) : Prop :=
  ∀ i, ∃ x : ℤ, (D:ℚ)*(f i).eval t=(x:ℚ)

theorem gcd_step (n : ℤ) (f : Fin 3 → ℚ[X])
    (level : ∀ t : ℚ, ∑ i,((f i).eval t)^3=(n:ℚ)) (s t : ℚ) (a b : ℕ)
    (ha : 0<a) (left : Clears a f s) (right : Clears b f t) :
    IsSumOfThreeCubes (((a.gcd b:ℕ):ℤ)^3*n) := by
  let g := a.gcd b
  let A := a/g
  let B := b/g
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ ha
  have cop : IsCoprime (A:ℤ) (B:ℤ) := Int.isCoprime_iff_nat_coprime.mpr
    (by simpa only [Int.natAbs_natCast] using (show A.Coprime B from Nat.coprime_div_gcd_div_gcd (m:=a) (n:=b) hg))
  have ag : A*g=a := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have bg : B*g=b := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  let F := fun i => C (g:ℚ)*f i
  have l (u : ℚ) : ∑ i,((F i).eval u)^3=(((g:ℤ)^3*n:ℤ):ℚ) := by
    simp only [F,eval_mul,eval_C,mul_pow,←Finset.mul_sum,level]
    push_cast
    rfl
  have clear (v : ℚ) (k d : ℕ) (kd : k*g=d) (h : Clears d f v) :
      ∀ i, ∃ x : ℤ, ((k:ℤ):ℚ)*(F i).eval v=(x:ℚ) := by
    intro i
    obtain ⟨x,eq⟩ := h i
    refine ⟨x,?_⟩
    simp only [F,eval_mul,eval_C,Int.cast_natCast,←mul_assoc,←Nat.cast_mul,kd,eq]
  obtain ⟨x,y,z,e⟩ := FixedTargetRationalGluing.same_level ((g:ℤ)^3*n) F l s t A B cop
    (clear s A a ag left) (clear t B b bg right)
  exact ⟨x,y,z,e.symm⟩

/-- For each possible nontrivial denominator a, a curve with one endpoint
cleared by a and a second endpoint whose denominator misses any full prime
power of a suffices for the general theorem. -/
theorem descent (n : ℤ) (admissible : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]))
    (move : ∀ a : ℕ, 1<a → IsSumOfThreeCubes ((a:ℤ)^3*n) →
      ∃ (b : ℕ) (f : Fin 3 → ℚ[X]) (s t : ℚ), ¬a∣b ∧
      (∀ v : ℚ, ∑ i,((f i).eval v)^3=(n:ℚ)) ∧ Clears a f s ∧ Clears b f t) :
    IsSumOfThreeCubes n := by
  classical
  let ok (a : ℕ) := 0<a ∧ IsSumOfThreeCubes ((a:ℤ)^3*n)
  have ex : ∃ a,ok a := by
    obtain ⟨D,hd,_,rep⟩ := FiniteDenominators.avoid n admissible 1 (by decide)
    exact ⟨D.toNat,by omega,by simpa only [Int.toNat_of_nonneg hd.le] using rep⟩
  let a := Nat.find ex
  obtain ⟨ha,rep⟩ := Nat.find_spec ex
  by_cases one : a=1
  · change IsSumOfThreeCubes ((a:ℤ)^3*n) at rep
    simpa [one] using rep
  · obtain ⟨b,f,s,t,bad,lev,ls,rt⟩ := move a (by change 0<a at ha; omega) rep
    have new := gcd_step n f lev s t a b ha ls rt
    have bound : a≤a.gcd b := Nat.find_min' ex ⟨Nat.gcd_pos_of_pos_left _ ha,new⟩
    have same : a.gcd b=a := le_antisymm (Nat.gcd_le_left _ ha) bound
    exact False.elim (bad (same ▸ Nat.gcd_dvd_right a b))

#print axioms gcd_step
#print axioms descent
end ThreeCubesResearch.FixedTargetGcdDescent
