import HBMTranslatedHeckeSharpTransfer
import HBMTranslatedHeckeSharpRate
import HBMTranslatedHeckeFullTestPNT

/-! Uniform prime estimates for genuine ideal harmonics with nonprincipal square. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeFullSharpPNT
open NumberField NumberField.Units Complex HBMTranslatedIdealCounting HBMTranslatedHeckePositivity
  HBMTranslatedHeckeSmoothIdealSaving HBMTranslatedHeckeUnitTwist HBMTranslatedHeckePerronTest
  HBMTranslatedHeckeSharpTransfer HBMTranslatedHeckeSharpWeight HBMTranslatedHeckeSharpRate
open scoped Classical nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

theorem uniform (deg : Module.finrank ℚ K=3) :
    ∃ B c H₀ : ℝ,0<B ∧ 0<c ∧ 1≤H₀ ∧ ∀ (q : ℕ) [NeZero q] (_ : 1<q)
      (χ : MulChar ((𝓞 K)⧸Ideal.span {(q:𝓞 K)}) ℂ)
      (t : Fin (rank K)→ℝ) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase)
      (_ : HBMTranslatedHeckePositiveLift.Realizes (modulus q) χ t ν)
      (_ : imprimitive (modulus (K:=K) q).val (ν^2)≠imprimitive (modulus (K:=K) q).val 1)
      (H : ℝ),H₀≤H → (q:ℝ)*(1+‖t‖)≤Real.exp H →
      ‖sharp (imprimitive (modulus (K:=K) q).val ν) (Real.exp (H^2))‖≤B*Real.exp (H^2-c*H) := by
  obtain ⟨B,c,H₀,Bp,cp,base,all⟩ := HBMTranslatedHeckeFullTestPNT.uniform deg
  let d:=min 1 (c/2)
  have dp : 0<d := lt_min zero_lt_one (by positivity)
  have ds : d≤1 := min_le_left _ _
  have dc : 2*d≤c := by linarith [min_le_right (1:ℝ) (c/2)]
  have l0 : 0≤loss d := by unfold loss;have:=Real.log_nonneg (show (1:ℝ)≤2 by norm_num);positivity
  refine ⟨B+loss d,d/2,H₀,by linarith,by positivity,base,?_⟩
  intro q inst ql χ t ν r nq H large level
  let X:=Real.exp (H^2)
  let b:=Real.exp (-d*H)
  let a:=imprimitive (modulus (K:=K) q).val ν
  have h1:=base.trans large
  have hp:=zero_lt_one.trans_le h1
  have x1 : 1≤X := Real.one_le_exp (sq_nonneg H)
  have bp : 0<b := Real.exp_pos _
  have b1 : b≤1 := Real.exp_le_one_iff.2 (by nlinarith [mul_pos dp hp])
  let T:=test b bp b1
  have s := all q ql χ t ν r nq T H large level
  have e := error a (omitted_norm _ ν) x1 bp b1
  rw [deg,Nat.cast_ofNat] at e
  have tri : b*‖sharp a X‖≤‖primeSum T a X‖+‖primeSum T a X-(b:ℂ)*sharp a X‖ := by
    have eq : (b:ℂ)*sharp a X=primeSum T a X-(primeSum T a X-(b:ℂ)*sharp a X) := by ring
    calc
      _ = ‖(b:ℂ)*sharp a X‖ := by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos bp]
      _ = ‖primeSum T a X-(primeSum T a X-(b:ℂ)*sharp a X)‖ := congrArg (fun z : ℂ => ‖z‖) eq
      _ ≤ _ := norm_sub_le _ _
  have estimate : ‖sharp a X‖≤B*Real.exp (H^2-c*H)/b+(b*X+1)*3*Real.log (2*X) := by
    apply le_of_mul_le_mul_left (a:=b)
    · apply (tri.trans (add_le_add s e)).trans_eq
      field_simp [bp.ne']<;>ring
    · exact bp
  exact estimate.trans (rate Bp.le dp ds dc h1)

#print axioms uniform
end ThreeCubesResearch.HBMTranslatedHeckeFullSharpPNT
