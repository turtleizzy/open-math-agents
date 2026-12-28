import Dec28EBProject
import Dec28EBSecIdentity

/-! Integral norm identities for secants. -/
namespace ThreeCubesResearch.FixedGrid

open NormGrid EisensteinResidual QuadraticAlgebra CubicPath

def deltaS (P Q : Point ℤ) := delta (H P) (H Q) (S P) (S Q)
def deltaC (P Q : Point ℤ) := delta (liftE (H P)) (liftE (H Q)) (C P) (C Q)

def combine (a b : ℤ) (P Q : Point ℤ) : Point ℤ := fun i => a*P i-b*Q i

def move (n : ℤ) (P V : Point ℤ) : Point ℤ :=
  combine (F n V) (3*mix n V P) P V

theorem S_comb (a b : ℤ) (P Q : Point ℤ) :
    S (combine a b P Q) = a*S P-b*S Q := by unfold S combine; ring

theorem C_comb (a b : ℤ) (P Q : Point ℤ) :
    C (combine a b P Q) = (a:Eis)*C P-(b:Eis)*C Q := by
  apply QuadraticAlgebra.ext <;> simp [C,combine]

theorem H_comb (a b : ℤ) (P Q : Point ℤ) :
    H (combine a b P Q) = delta (H Q) (H P) a b := by
  apply Vec.ext <;> simp only [H,combine,delta,diff,sc] <;> ring

theorem S_scale (a : ℤ) (P : Point ℤ) : S (scale a P) = a*S P := by
  unfold S scale; ring

theorem C_scale (a : ℤ) (P : Point ℤ) : C (scale a P) = (a:Eis)*C P := by
  apply QuadraticAlgebra.ext <;> simp [C,scale]

theorem H_scale (a : ℤ) (P : Point ℤ) : H (scale a P) = sc a (H P) := by
  apply Vec.ext <;> simp [H,scale,sc]

theorem chord_comb (n : ℤ) (P Q : Point ℤ) :
    chord n P Q = combine (mix n Q P) (mix n P Q) P Q := rfl

theorem S_delta (n : ℤ) (P Q : Point ℤ) :
    N n (deltaS P Q) = S Q^3*F n P - S P^3*F n Q +
      3*S P*S Q*S (chord n P Q) := by
  rw [chord_comb,S_comb]
  simpa only [deltaS,H,S,F,mix,one_mul] using
    norm_delta n (P 0) (P 1) (P 2) (P 3) (Q 0) (Q 1) (Q 2) (Q 3) 1 (by simp)

theorem C_delta (n : ℤ) (P Q : Point ℤ) :
    N (n:Eis) (deltaC P Q) = C Q^3*(F n P:Eis) - C P^3*(F n Q:Eis) +
      3*C P*C Q*C (chord n P Q) := by
  rw [chord_comb,C_comb]
  let w : Eis := ⟨0,1⟩
  have u : w^3=1 := by
    apply QuadraticAlgebra.ext <;> norm_num [w,pow_succ]
  have g (X : Point ℤ) : C X=(X 0:Eis)+w*(X 1:Eis) := by
    apply QuadraticAlgebra.ext <;> simp [C,w]
  simp only [deltaC,H,liftE,g,F,mix,Int.cast_add,Int.cast_pow,Int.cast_neg,
    Int.cast_mul,Int.cast_sub,Int.cast_zero]
  exact norm_delta _ _ _ _ _ _ _ _ _ w u

theorem H_delta (n : ℤ) (P Q : Point ℤ) :
    mul n (deltaS P Q) (factor n (deltaC P Q)) =
      plus (delta (prod3 n (H P)) (prod3 n (H Q)) (F n P) (F n Q))
        (mul n (mul n (H P) (H Q)) (H (scale 3 (chord n P Q)))) := by
  rw [chord_comb,H_scale,H_comb]
  exact row_delta n (P 0) (P 1) (P 2) (P 3) (Q 0) (Q 1) (Q 2) (Q 3)

#print axioms C_delta
#print axioms H_delta

end ThreeCubesResearch.FixedGrid
