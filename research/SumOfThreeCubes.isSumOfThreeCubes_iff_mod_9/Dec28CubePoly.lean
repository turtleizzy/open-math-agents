import Dec28CubeJet

/-! A degree 34 substitution creates a second coprime cube factor on the selected progression. -/
namespace ThreeCubesResearch.CubeFactor

def arg (u : ℤ) : ℤ := 14112^3*u

def layer (u : ℤ) : ℤ :=
  let a := arg u
  1+3855122432*u*(8*a^3-60*a^2+258*a-557)

def first (a : ℤ) : ℤ := -336*(a-1)*P a

def second (a : ℤ) : ℤ := -9220*a^3+54732*a^2-159159*a+193405

def expandRoot (u : ℤ) : ℤ :=
  let a := arg u
  14112 + first a * layer u + second a * layer u ^ 2

def grown (u : ℤ) : ℤ := u * expandRoot u ^ 3

def factor (u : ℤ) : ℤ := (1-grown u) * layer u

theorem layer_eq (u : ℤ) : H (arg u) = 729 * layer u := by
  unfold H layer arg
  ring

private def remainder (u : ℤ) : ℤ :=
  let a := arg u
  729 + 243*1792336896*u*
    (704*a^5-3936*a^4+7896*a^3-45560*a^2+159186*a-145377)

set_option maxHeartbeats 1200000 in
theorem layer_cube (u : ℤ) : layer u ^ 3 ∣ H (grown u) := by
  unfold grown expandRoot
  apply substitute (arg u) _ _ _ _ _ _ (layer_eq u) _ rfl rfl rfl
  refine ⟨remainder u,?_⟩
  unfold remainder slope curve layer first second P arg
  ring

theorem product_cube (u : ℤ) :
    factor u ^ 3 ∣ 729-grown u*P (grown u)^3 := by
  rw [inverse_cube, factor, mul_pow]
  exact mul_dvd_mul_left _ (layer_cube u)

#print axioms product_cube

end ThreeCubesResearch.CubeFactor
