import Dec29ICNCenterBox

/-! Integer box count after clearing the common denominator. -/
namespace ThreeCubesResearch.Switch

variable {X D V R M : ℤ}

theorem fit_aux (d : 0< D) (v : 0< V) (r : 0< R)
    (bd : 4*R*M+D*V< R^2*V) :
    D*(4*R*M/(D*V)+1)<(R+1)^2 := by
  have w := Int.ediv_mul_le (4*R*M) (mul_pos d v).ne'
  apply lt_of_mul_lt_mul_right _ v.le
  linarith [mul_pos r v]

theorem fit (p : 6≤ X) (d : 0< D) (b : D≤ X^133395) :
    D*(4*X^67546*X^429700/(D*X^363801)+1)<(X^67546+1)^2 := by
  have u : 1< X := by omega
  apply fit_aux d (by positivity) (by positivity)
  calc
    _ ≤ X*X^67546*X^429700+X^133395*X^363801 := by gcongr;omega
    _ = X^497247+X^497196 := by rw [←pow_succ',←pow_add,←pow_add]
    _ ≤ X^497247+X^497247 := by gcongr <;> omega
    _ ≤ X*X^497247 := by rw [←two_mul];gcongr;omega
    _ < _ := by rw [←pow_succ',←pow_mul,←pow_add];exact pow_lt_pow_right₀ u (by decide)

#print axioms fit

end ThreeCubesResearch.Switch
