import HBMTranslatedHeckeFullSharpDegreeOne
import HBMTranslatedHeckePrincipalSharpDegreeOne

/-! The same de la Vallée Poussin bound for short annuli, including the
principal main term and all ideal harmonics with nonprincipal square. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeFullSharpAnnulus
open NumberField NumberField.Units Complex HBMTranslatedIdealCounting HBMTranslatedHeckePositivity
  HBMTranslatedHeckeSmoothIdealSaving HBMTranslatedHeckeUnitTwist HBMTranslatedHeckeSharpDegreeOne
  HBMTranslatedHeckeEuler
open scoped Classical nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

theorem interval (S : ℝ→ℂ) (main : ℂ) {B c H₀ H Z : ℝ} (bp : 0≤B) (cp : 0≤c) (h0 : 0≤H₀) (hh : H₀≤H)
    (h : ∀ h : ℝ,H≤h → ‖S (Real.exp (h^2))-main*(Real.exp (h^2):ℝ)‖≤ B*Real.exp (h^2-c*h))
    (lo : Real.exp (H^2)≤Z) (hi : Z≤2*Real.exp (H^2)) :
    ‖(S Z-S (Real.exp (H^2)))-main*((Z:ℂ)-(Real.exp (H^2):ℝ))‖≤(3*B)*Real.exp (H^2-c*H) := by
  let V:=Real.sqrt (Real.log Z)
  have hp : 0≤H:=h0.trans hh
  have z1 : 1≤Z := (Real.one_le_exp (sq_nonneg H)).trans lo
  have zp:=zero_lt_one.trans_le z1
  have ll:=Real.log_le_log (Real.exp_pos _) lo
  rw [Real.log_exp] at ll
  have v2 : V^2=Real.log Z := Real.sq_sqrt (Real.log_nonneg z1)
  have hv : H≤V := by nlinarith [Real.sqrt_nonneg (Real.log Z)]
  have ez : Real.exp (V^2)=Z := v2 ▸ Real.exp_log zp
  have upper:=h V hv;rw [ez] at upper
  have opt : Real.exp (V^2-c*V)≤2*Real.exp (H^2-c*H) := by
    rw [sub_eq_add_neg,Real.exp_add,ez,sub_eq_add_neg,Real.exp_add]
    have e : Real.exp (-(c*V))≤Real.exp (-(c*H)) := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hv cp))
    calc
      _ ≤ (2*Real.exp (H^2))*Real.exp (-(c*H)) := mul_le_mul hi e (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  have eq : S Z-S (Real.exp (H^2))-main*((Z:ℂ)-(Real.exp (H^2):ℝ))=
      (S Z-main*(Z:ℂ))-(S (Real.exp (H^2))-main*(Real.exp (H^2):ℝ)) := by ring
  calc
    _ ≤ ‖S Z-main*(Z:ℂ)‖+‖S (Real.exp (H^2))-main*(Real.exp (H^2):ℝ)‖ := eq ▸ norm_sub_le _ _
    _ ≤ B*(2*Real.exp (H^2-c*H))+B*Real.exp (H^2-c*H) := add_le_add (upper.trans (mul_le_mul_of_nonneg_left opt bp)) (h H le_rfl)
    _ = _ := by ring

theorem nonreal (deg : Module.finrank ℚ K=3) : ∃ B c H₀ : ℝ,0<B ∧ 0<c ∧ 1≤H₀ ∧
    ∀ (q : ℕ) [NeZero q] (_ : 1<q) (χ : MulChar ((𝓞 K)⧸Ideal.span {(q:𝓞 K)}) ℂ)
    (t : Fin (rank K)→ℝ) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase)
    (_ : HBMTranslatedHeckePositiveLift.Realizes (modulus q) χ t ν)
    (_ : imprimitive (modulus (K:=K) q).val (ν^2)≠imprimitive (modulus (K:=K) q).val 1),
    ∀ (H Z : ℝ),H₀≤H → (q:ℝ)*(1+‖t‖)≤Real.exp H → Real.exp (H^2)≤Z → Z≤2*Real.exp (H^2) →
    let a:=imprimitive (modulus (K:=K) q).val ν
    ‖prime a Z-prime a (Real.exp (H^2))‖≤B*Real.exp (H^2-c*H) := by
  obtain ⟨B,c,H₀,bp,cp,base,all⟩:=HBMTranslatedHeckeFullSharpDegreeOne.uniform deg
  refine ⟨3*B,c,H₀,by positivity,cp,base,?_⟩
  intro q inst ql χ t ν r nc H Z hh level lo hi a
  have p (h : ℝ) (hp : H≤h) := all q ql χ t ν r nc h (hh.trans hp) (level.trans (Real.exp_le_exp.2 hp))
  simpa using interval (prime a) 0 bp.le cp.le (zero_le_one.trans base) hh (by simpa using p) lo hi

theorem principal (deg : Module.finrank ℚ K=3) : ∃ B c H₀ : ℝ,0<B ∧ 0<c ∧ 1≤H₀ ∧
    ∀ (Q : NZ K) (H Z : ℝ),H₀≤H → (norm K Q:ℝ)≤Real.exp H →
    Real.exp (H^2)≤Z → Z≤2*Real.exp (H^2) →
    let a:=imprimitive Q.val 1
    ‖(prime a Z-prime a (Real.exp (H^2)))-((Z:ℂ)-(Real.exp (H^2):ℝ))‖≤B*Real.exp (H^2-c*H) := by
  obtain ⟨B,c,H₀,bp,cp,base,all⟩:=HBMTranslatedHeckePrincipalSharpDegreeOne.uniform deg
  refine ⟨3*B,c,H₀,by positivity,cp,base,?_⟩
  intro Q H Z hh level lo hi a
  have p (h : ℝ) (hp : H≤h) := all Q h (hh.trans hp) (level.trans (Real.exp_le_exp.2 hp))
  simpa using interval (prime a) 1 bp.le cp.le (zero_le_one.trans base) hh (by simpa using p) lo hi

#print axioms nonreal
#print axioms principal
end ThreeCubesResearch.HBMTranslatedHeckeFullSharpAnnulus
