import Dec29ICNComposition

/-! The cubic-algebra norm in integral coordinates. -/
namespace ThreeCubesResearch.ICN.Tensor
open Matrix

variable {R : Type*} [CommRing R]

def cols (A : Mat R) (v : V R) : Mat R :=
  (Matrix.of ![v, A *ᵥ v, A *ᵥ A *ᵥ v])ᵀ

def action (A : Mat R) (g : V R) : Mat R :=
  g 0 • 1 + g 1 • A + g 2 • (A * A)

theorem det_cols (A : Mat R) (v : V R) : (cols A v).det = J A v := by
  rw [cols, det_transpose, J, triple_product_eq_det]
  rfl

theorem cols_action (A : Mat R) (v g : V R) :
    cols A v *ᵥ g = action A g *ᵥ v := by
  rw [action, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, smul_mulVec,
    one_mulVec, ← mulVec_mulVec]
  ext i
  change (cols A v i) ⬝ᵥ g = _
  simp [vec3_dotProduct, cols]
  ring

theorem action_comm (A : Mat R) (g : V R) : Commute A (action A g) := by
  show A * action A g = action A g * A
  simp only [action, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]

theorem cyclic (A : Mat R) (v : V R) (h : J A v ^ 2 = 1) (w : V R) :
    ∃ g : V R, action A g *ᵥ v = w := by
  refine ⟨J A v • ((cols A v).adjugate *ᵥ w), ?_⟩
  rw [← cols_action, mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec,
    one_mulVec, det_cols, smul_smul, ← pow_two, h, one_smul]

theorem cyclic_unique (A : Mat R) (v : V R) :
    J A v ^ 2 = 1 → ∀ w : V R, ∃! g : V R, action A g *ᵥ v = w := by
  intro h w
  obtain ⟨g,hg⟩ := cyclic A v h w
  refine ⟨g,hg,?_⟩
  intro x hx
  rw [← hg, ← cols_action, ← cols_action] at hx
  have h₁ := congrArg (fun a => J A v • ((cols A v).adjugate *ᵥ a)) hx
  simpa only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, det_cols,
    smul_smul, ← pow_two, h, one_smul] using h₁

theorem G_norm [IsDomain R] (p q v : V R) (hp : f p ≠ 0) (g : V R) :
    G p q (action (T p q) g *ᵥ v) = (action (T p q) g).det * G p q v :=
  G_comm _ _ _ hp _ (action_comm _ _)

theorem char_det (p q : V R) (z : R) :
    f p * (z • (1 : Mat R) - T p q).det = f (z • p - f p • q) := by
  have hs : P (f p • q) = f p • P q := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P] <;> ring
  rw [← det_P p, ← det_mul, det_P p, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
    T, ← Matrix.mul_assoc, mul_adjugate, Matrix.smul_mul, Matrix.one_mul, det_P,
    ← hs, ← P_diff, det_P]

theorem det_T (p q : V R) : (T p q).det = f p ^ 2 * f q := by
  rw [T, det_mul, det_adjugate, det_P, det_P]
  simp

theorem orbit [IsDomain R] (p q v : V R) (hp : f p ≠ 0) (j : ℕ) :
    G p q ((T p q ^ j) *ᵥ v) = (f p ^ 2 * f q) ^ j * G p q v := by
  rw [G_comm _ _ _ hp _ ((Commute.refl _).pow_right j), det_pow, det_T]

#print axioms det_cols
#print axioms cols_action
#print axioms action_comm
#print axioms cyclic
#print axioms cyclic_unique
#print axioms G_norm
#print axioms char_det
#print axioms det_T
#print axioms orbit
end ThreeCubesResearch.ICN.Tensor
