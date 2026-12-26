import Dec26HQDetermine

/-! A quartic third coordinate and a trace of degree at most three
cannot produce a unit trace on a level of 3-adic valuation one. -/
namespace ThreeCubesResearch.QuarticTrace
open Polynomial
local notation "v" => padicValRat 3
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

variable {P n : ℚ} {Z S W : ℚ[X]}

private theorem shifts {y w L : ℚ} (hn : v n=1) (hp : P≠0) (hpv : v P=0)
    (hw : w≠0) (hL : L≠0) (hl : 3*P*w^2=4*L^3) (hy : y≠0) (hyv : v y=0) :
    ∃ k : ℤ, v (n/L^3)= -2+6*k ∧ v (y/(3*w))= -2+3*k := by
  have hn0 : n≠0 := by intro he; rw [he,padicValRat.zero] at hn; omega
  have e := congrArg (padicValRat 3) hl
  rw [padicValRat.mul (by positivity) (pow_ne_zero 2 hw),padicValRat.mul (by decide) hp,
    padicValRat.mul (by decide) (pow_ne_zero 3 hL),val3,hpv,val4,padicValRat.pow,
    padicValRat.pow] at e
  refine ⟨v L-v w,?_,?_⟩
  · rw [padicValRat.div hn0 (pow_ne_zero 3 hL),hn,padicValRat.pow]
    omega
  · rw [padicValRat.div hy (by positivity),hyv,padicValRat.mul (by decide) hw,val3]
    omega

private theorem rescale {L w z x y t : ℚ} (hl : 3*P*w^2=4*L^3)
    (hw : w≠0) (hL : L≠0)
    (he : 3*P*x^2+P*y^2=4*((L*z)^3+n))
    (ht : y/(3*w)=t) :
    (x/w)^2+3*t^2=z^3+n/L^3 := by
  rw [←ht]
  field_simp
  linear_combination (3*w^2*he-(3*x^2+y^2)*hl)/4

/-- All parameters, without any integrality hypothesis on the coefficients. -/
theorem obstruction (h : Equation n P Z S W)
    (hn : v n=1) (hp : P≠0) (hpv : v P=0)
    (hz : Z.natDegree=4) (hs : S.natDegree≤3)
    (t : ℚ) (ht : S.eval t ≠ 0) : v (S.eval t) ≠ 0 := by
  intro hv
  obtain ⟨hw,hl⟩ := leading h hp hz hs
  have hw0 : W.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (by intro he; rw [he,natDegree_zero] at hw; omega)
  have hL : Z.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (by intro he; rw [he,natDegree_zero] at hz; omega)
  obtain ⟨k,hk,htk⟩ := shifts hn hp hpv hw0 hL hl ht hv
  obtain ⟨u,a,b,c,hz'⟩ := depressed hz
  obtain ⟨e,f,l,j,hs'⟩ := cubic_form hs u (3*W.leadingCoeff)
  let F := C (W.leadingCoeff⁻¹)*W.comp (X+C u)
  have hd : F.natDegree=6 := by
    unfold F
    rw [natDegree_C_mul (inv_ne_zero hw0),natDegree_comp,natDegree_X_add_C,hw,mul_one]
  have h₁ : F.leadingCoeff=1 := by
    unfold F
    rw [leadingCoeff_mul,leadingCoeff_C,leadingCoeff_comp (by rw [natDegree_X_add_C]; decide),
      leadingCoeff_X_add_C,one_pow,mul_one,inv_mul_cancel₀ hw0]
  have hF : ∀ x, (F.eval x)^2+3*short e f l j x^2 =
      base a b c x^3+n/Z.leadingCoeff^3 := by
    intro x
    have he := h (x+u)
    rw [hz'] at he
    have ef : F.eval x=W.eval (x+u)/W.leadingCoeff := by
      simp only [F,eval_mul,eval_C,eval_comp,eval_add,eval_X]
      ring
    rw [ef]
    exact rescale hl hw0 hL he (hs' x)
  obtain ⟨d,hD⟩ := determine hd h₁ hF
  apply normalized hD hk (t-u)
  rw [←hs',sub_add_cancel]
  exact htk

#print axioms obstruction
end ThreeCubesResearch.QuarticTrace
