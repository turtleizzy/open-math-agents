import HBMTranslatedHeckeDedekindGrowth
import HBMTranslatedHeckeOmitted

/-! The meromorphic principal Hecke product with all primes of an
arbitrary ideal modulus omitted, including a uniform polynomial bound. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckePrincipalOmittedContinuation
open NumberField Complex Finset HBMTranslatedIdealCounting HBMTranslatedHeckeEuler HBMTranslatedHeckePositivity
  HBMTranslatedHeckeOmitted HBMTranslatedHeckeDedekindContinuation
open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

def factor (Q : NZ K) (s : ℂ) (P : PrimeIdeals K) := if P.val.val⊔Q.val=⊤ then 1 else 1-(norm K P.val:ℂ)^(-s)
def removed (Q : NZ K) (s : ℂ) := ∏ P∈excluded Q,factor Q s P
def regularized (deg : Module.finrank ℚ K=3) (Q : NZ K) (s : ℂ) := cleared deg s*removed Q s

theorem local_small (P : PrimeIdeals K) {s : ℂ} (sp : 0<s.re) : ‖(norm K P.val:ℂ)^(-s)‖<1 := by
  rw [Complex.norm_natCast_cpow_of_pos (positive P.val),Complex.neg_re,←Real.rpow_zero (norm K P.val:ℝ)]
  exact Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast norm_gt_one P) (neg_lt_zero.2 sp)

theorem factor_ne (Q : NZ K) {s : ℂ} (sp : 0<s.re) (P : PrimeIdeals K) : factor Q s P≠0 := by
  unfold factor;split
  · exact one_ne_zero
  · intro h;have eq:=sub_eq_zero.1 h
    have norm:=local_small P sp
    rw [←eq,norm_one] at norm;exact (lt_irrefl _ norm)

theorem correction (Q : NZ K) {s : ℂ} (sp : 1<s.re) :
    productValue (imprimitive Q.val 1) s=productValue (imprimitive (⊤ : Ideal (𝓞 K)) 1) s*removed Q s := by
  have fin : HasProd (factor Q s) (removed Q s) := hasProd_prod_of_ne_finset_one (fun P out => by
    have gd : P.val.val⊔Q.val=⊤ := of_not_not (mt (all_bad Q P) out)
    simp [factor,gd])
  let fullTerm (P : PrimeIdeals K):=(1-localTerm (imprimitive (⊤ : Ideal (𝓞 K)) 1) s P)⁻¹
  let restTerm (P : PrimeIdeals K):=(1-localTerm (imprimitive Q.val 1) s P)⁻¹
  have full : HasProd fullTerm (productValue (imprimitive (⊤ : Ideal (𝓞 K)) 1) s) :=
    (euler _ (omitted_norm (⊤ : Ideal (𝓞 K)) 1) sp).1.multipliable.hasProd
  have eq (P : PrimeIdeals K) : restTerm P=fullTerm P*factor Q s P := by
    by_cases good : P.val.val⊔Q.val=⊤
    · simp [restTerm,fullTerm,localTerm,imprimitive,factor,good]
    · have ne : 1-(norm K P.val:ℂ)^(-s)≠0 := by simpa [factor,good] using factor_ne Q (zero_lt_one.trans sp) P
      simp [restTerm,fullTerm,localTerm,imprimitive,factor,good,ne]
  exact ((full.mul fin).congr_fun eq).tprod_eq

theorem regular_at (deg : Module.finrank ℚ K=3) (Q : NZ K) (s : ℂ) (sp : 2/3<s.re) :
    DifferentiableAt ℂ (regularized deg Q) s := by
  apply (HBMTranslatedHeckeDedekindContinuation.regular_at deg s sp).mul (DifferentiableAt.fun_finsetProd (fun P _ => ?_))
  unfold factor
  split
  · exact differentiableAt_const _
  · exact (differentiableAt_id.neg.const_cpow (.inl (Nat.cast_ne_zero.2 (positive P.val).ne'))).const_sub 1

theorem agrees (deg : Module.finrank ℚ K=3) (Q : NZ K) (s : ℂ) (sp : 1<s.re) :
    regularized deg Q s=(s-1)*productValue (imprimitive Q.val 1) s := by
  rw [regularized,euler_agrees deg s sp,correction Q sp,mul_assoc]

theorem removed_ne (Q : NZ K) {s : ℂ} (sp : 0<s.re) : removed Q s≠0 :=
  Finset.prod_ne_zero_iff.2 (fun P _ => factor_ne Q sp P)

theorem norm_removed (Q : NZ K) {s : ℂ} (sp : 0<s.re) : ‖removed Q s‖≤norm K Q := by
  have lim (P : PrimeIdeals K) : ‖factor Q s P‖≤2 := by
    unfold factor;split
    · norm_num
    · have h:=norm_sub_le (1:ℂ) ((norm K P.val:ℂ)^(-s));rw [norm_one] at h;linarith [local_small P sp]
  have n : 2^(excluded Q).card≤norm K Q := (Nat.pow_le_pow_right (by decide : 0<2) (card_excluded Q)).trans
    (Nat.pow_log_le_self 2 (positive Q).ne')
  rw [removed,norm_prod]
  exact (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => lim i)).trans
    (by simpa using (show (2:ℝ)^(excluded Q).card≤norm K Q by exact_mod_cast n))

theorem polynomial (deg : Module.finrank ℚ K=3) :
    ∃ A : ℝ,1≤A ∧ ∀ (Q : NZ K) (s : ℂ),3/4 ≤ s.re → s.re≤2 →
      ‖regularized deg Q s‖≤A*(norm K Q)*(1+‖s‖)^3 := by
  obtain ⟨A,a1,b⟩:=HBMTranslatedHeckeDedekindGrowth.polynomial deg
  refine ⟨A,a1,?_⟩
  intro Q s lo hi
  rw [regularized,norm_mul,mul_right_comm A]
  exact mul_le_mul (b s lo hi) (norm_removed Q (by linarith)) (norm_nonneg _) (by have:=zero_lt_one.trans_le a1;positivity)

#print axioms correction
#print axioms regular_at
#print axioms agrees
#print axioms polynomial
end ThreeCubesResearch.HBMTranslatedHeckePrincipalOmittedContinuation
