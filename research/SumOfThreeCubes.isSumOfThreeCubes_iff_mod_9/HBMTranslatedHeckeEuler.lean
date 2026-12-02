import HBMTranslatedHeckeAbsolute
import HBMTranslatedHeckePhase
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-! A genuine Euler product for unitary ideal characters is absolutely
convergent and nonzero on Re(s)>1, including imprimitive products with
omitted Euler factors. No prime-ideal theorem or zero-free region
reaching across 1 is asserted. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeEuler
open NumberField HBMTranslatedIdealCounting HBMTranslatedHeckeAbsolute
  HBMTranslatedHeckeUnitTwist HBMTranslatedHeckePhase
open scoped nonZeroDivisors Classical
variable {K : Type*} [Field K] [NumberField K]
abbrev PrimeIdeals (K : Type*) [Field K] [NumberField K] := {I : NZ K // I.val.IsMaximal}
def localTerm (a : PrimeIdeals K→ℂ) (s : ℂ) (P : PrimeIdeals K) :=
  a P*(norm K P.val:ℂ)^(-s)

theorem norm_gt_one (P : PrimeIdeals K) : 1<norm K P.val := by
  let : P.val.val.IsMaximal := P.property
  obtain ⟨p,e,ep,_,pp,h⟩ := Ideal.exists_prime_and_absNorm_eq_pow P.val.val
  change 1<P.val.val.absNorm
  rw [h];exact Nat.one_lt_pow (by omega) pp.one_lt

theorem factor_bound (a : PrimeIdeals K→ℂ) (unit : ∀ P,‖a P‖≤1) (s : ℂ) (P : PrimeIdeals K) :
    ‖localTerm a s P‖≤(norm K P.val:ℝ)^(-s.re) := by
  rw [localTerm,norm_mul,Complex.norm_natCast_cpow_of_pos (positive P.val),Complex.neg_re]
  simpa using mul_le_mul_of_nonneg_right (unit P) (Real.rpow_nonneg (Nat.cast_nonneg (norm K P.val)) (-s.re))

theorem local_sum (a : PrimeIdeals K→ℂ) (unit : ∀ P,‖a P‖≤1) {s : ℂ} (hs : 1<s.re) :
    Summable fun P => ‖localTerm a s P‖ := by
  have H := (summable_ideals K hs).subtype (fun I : NZ K => I.val.IsMaximal)
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (factor_bound a unit s) H

theorem euler (a : PrimeIdeals K→ℂ) (unit : ∀ P,‖a P‖≤1) {s : ℂ} (hs : 1<s.re) :
    HasProd (fun P => (1-localTerm a s P)⁻¹)
      (Complex.exp (∑' P,-Complex.log (1-localTerm a s P))) ∧
    (∏' P,(1-localTerm a s P)⁻¹)≠0 := by
  have small (P : PrimeIdeals K) : ‖localTerm a s P‖<1 := by
    apply (factor_bound a unit s P).trans_lt
    rw [←Real.rpow_zero (norm K P.val:ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast norm_gt_one P) (by linarith)
  have nz (P : PrimeIdeals K) : 1-localTerm a s P≠0 := fun h => by
    have eq := sub_eq_zero.1 h
    have l := small P;rw [←eq,norm_one] at l;exact (lt_irrefl _) l
  have e := (local_sum a unit hs).of_norm.clog_one_sub.neg.hasSum.cexp
  change HasProd (fun P => Complex.exp (-Complex.log (1-localTerm a s P))) _ at e
  simp only [Complex.exp_neg,Complex.exp_log (nz _)] at e
  exact ⟨e,e.tprod_eq.trans_ne (Complex.exp_ne_zero _)⟩

theorem genuine (Q : Ideal (𝓞 K)) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase) {s : ℂ} (hs : 1<s.re) :
    let a (P : PrimeIdeals K) : ℂ := if P.val.val⊔Q=⊤ then ((unitCircle (ν (FractionalIdeal.mk0 K P.val)):Circle):ℂ) else 0
    HasProd (fun P => (1-localTerm a s P)⁻¹)
      (Complex.exp (∑' P,-Complex.log (1-localTerm a s P))) ∧ (∏' P,(1-localTerm a s P)⁻¹)≠0 := by
  dsimp only
  apply euler _ _ hs
  intro P;split
  · exact (Circle.norm_coe _).le
  · norm_num

#print axioms euler
#print axioms genuine
end ThreeCubesResearch.HBMTranslatedHeckeEuler
