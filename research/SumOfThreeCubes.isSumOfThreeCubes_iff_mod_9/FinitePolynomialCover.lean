import PolynomialDenominatorSpectrum

/-! Full denominator avoidance on a finite union of polynomial curves forces
an integral point on one of the curves. -/
namespace ThreeCubesResearch.FinitePolynomialCover
open Polynomial PolynomialDenominatorSpectrum

theorem on_finite_union {ι : Type*} [Fintype ι] (f : ι → Fin 3 → ℚ[X])
    (avoid : ∀ M : ℕ, 0<M → ∃ (i : ι) (a : ℕ), M.Coprime a ∧ Occurs (f i) a) :
    ∃ (i : ι) (t : ℚ) (x : Fin 3 → ℤ), ∀ j,((f i) j).eval t=(x j:ℚ) := by
  classical
  choose d pos hit spec using fun i => spectrum (f i)
  let M := ∏ i,d i
  have hm : 0<M := Finset.prod_pos (fun i _ => pos i)
  obtain ⟨i,a,cp,ha⟩ := avoid M hm
  have dm : d i∣M := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  have one : d i=1 := Nat.eq_one_of_dvd_one
    (by simpa only [cp] using Nat.dvd_gcd dm ((spec i a).mp ha))
  obtain ⟨t,ht⟩ := hit i
  rw [one] at ht
  choose x hx using ht
  exact ⟨i,t,x,fun j => by simpa using hx j⟩

theorem fixed_target {ι : Type*} [Fintype ι] (n : ℤ) (f : ι → Fin 3 → ℚ[X])
    (level : ∀ i (t : ℚ), ∑ j,((f i j).eval t)^3=(n:ℚ))
    (avoid : ∀ M : ℕ, 0<M → ∃ (i : ι) (a : ℕ), M.Coprime a ∧ Occurs (f i) a) :
    SumOfThreeCubes.IsSumOfThreeCubes n := by
  obtain ⟨i,t,x,ex⟩ := on_finite_union f avoid
  have e := level i t
  simp only [Fin.sum_univ_three,ex] at e
  exact ⟨x 0,x 1,x 2,by exact_mod_cast e.symm⟩

#print axioms on_finite_union
#print axioms fixed_target
end ThreeCubesResearch.FinitePolynomialCover
