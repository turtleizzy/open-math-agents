import Dec28MarkedRoots

/-! A two-variable factor whose norm admits both local roots. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer
variable {n a b m : ℤ}

def numerator (n a b : ℤ) : Eis := J (a^3) (3*n*b^3)
def mass (n a b : ℤ) : ℤ := a^6+27*n^2*b^6

theorem numerator_norm (n a b : ℤ) : (numerator n a b).norm=mass n a b := by
  rw [numerator,norm_J]
  unfold mass
  ring

theorem numerator_rel (n : ℤ) (ea : a ≡ 1 [ZMOD m]) (eb : b ≡ 0 [ZMOD m]) :
    Rel m (numerator n a b) 1 := by
  have h := (eb.pow 3).mul_left (3*n)
  constructor
  · simpa [numerator,J] using (ea.pow 3).add h
  · simpa [numerator,J] using h.mul_left 2

theorem mass_roots (cp : IsCoprime (mass n a b) a) : Roots n (mass n a b) := by
  obtain ⟨s,t,h⟩ := cp
  have eq : t*a ≡ 1 [ZMOD mass n a b] := Int.modEq_iff_dvd.mpr ⟨s,by linear_combination -h⟩
  have dvd : mass n a b ∣ normSix n (t*b) := by
    have e : (t*a)^6 ≡ 1 [ZMOD mass n a b] := by simpa using eq.pow 6
    obtain ⟨u,eu⟩ := Int.modEq_iff_dvd.mp e
    refine ⟨u+t^6,?_⟩
    unfold normSix mass at *
    linear_combination eu
  obtain ⟨⟨q,eq₁⟩,⟨j,eq₂⟩⟩ := roots_six n (t*b)
  exact ⟨⟨q,eq₁.of_dvd dvd⟩,⟨j,eq₂.of_dvd dvd⟩⟩

end ThreeCubesResearch.CubicBalance
