import Dec28SampleRatio

/-! The three integer sextics on a fixed cubic chart respect every congruence. -/
namespace ThreeCubesResearch.SampleHeight

open NormGrid CubicBalance EisensteinResidual QuadraticAlgebra ResidualTransfer

def system (n C D : ℤ) (U : Vec ℤ) (t : ℤ) : T :=
  ![N n (G n C D t),(psi n C D t U).re,(psi n C D t U).im]

theorem system_compatible (n C D : ℤ) (U : Vec ℤ) : Compatible (system n C D U) := by
  intro m a b e j
  have p : Rel m (psi n C D a U) (psi n C D b U) := by
    have f {a b c d : ℤ} (h : a ≡ b [ZMOD m]) (q : c ≡ d [ZMOD m]) :
        Rel m (J a c) (J b d) := ⟨h.add q,q.mul_left _⟩
    apply norm_rel
    · exact f (((e.pow 2).mul_left (3*C)).add_left (C^2)) (e.mul_right _)
    · exact f (Int.ModEq.refl _) (e.mul_right _)
    exact f (Int.ModEq.refl _) (e.mul_right _)
  have u := ((e.pow 2).mul_left (3*C^2)).add_left (CubicBalance.W n C D)
  fin_cases j
  · exact ((((u.pow 3).add_right _).add_right _).sub
      (((u.mul_left (3*n)).mul_right _).mul_right _))
  · exact p.1
  exact p.2

def weights (d : ℤ) (β γ : Eis) : T :=
  let H := γ*star β
  ![β.norm^2,-(d^3*γ.norm)*ell H,-(d^3*γ.norm)*(H.re-2*H.im)]

theorem product_split (H V : Eis) :
    ell (H*V)=V.re*ell H+V.im*(H.re-2*H.im) := by
  simp [ell]
  ring

#print axioms system_compatible
#print axioms product_split

end ThreeCubesResearch.SampleHeight
