import Dec28CompressLink
import Dec28CompressLucas

/-! An exact output at three times a prime, beyond the first nondegenerate family. -/
namespace ThreeCubesResearch.Compress

open SumOfThreeCubes

def exampleN : ℤ := 10702839072138393

theorem prime_example :
    Nat.Prime 3567613024046131 ∧
    exampleN=3*3567613024046131 ∧
    Link 220038 36673 872 310363599 7958041 ∧
    level 220038 36673 872=exampleN ∧
    exampleN=310362727^3+(-310364471)^3+7958041^3 ∧
    IsSumOfThreeCubes exampleN ∧
    ¬∃ a b j c : ℤ, 6*c=A a b j ∧ v a b j≠0 ∧ value a b j c=exampleN := by
  have e : Link 220038 36673 872 310363599 7958041 := by
    convert new_link 1 1 13 using 1 <;> decide
  have f : level 220038 36673 872=exampleN := by decide
  refine ⟨big_prime,by decide,e,f,by decide,f ▸ e.solve,?_⟩
  rintro ⟨a,b,j,c,h,g,r⟩
  exact not_prime_power h g (by rw [r];decide) (by rw [r];decide)
    (Nat.prime_iff_prime_int.mp big_prime) 1 (by rw [r];decide)

#print axioms prime_example

end ThreeCubesResearch.Compress
