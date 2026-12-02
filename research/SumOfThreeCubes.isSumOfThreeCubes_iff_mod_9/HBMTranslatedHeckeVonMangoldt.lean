import HBMTranslatedHeckePrimeLogDerivative

/-! The negative logarithmic derivative written as an absolutely convergent
Dirichlet series indexed by genuine powers of prime ideals. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeVonMangoldt
open NumberField Complex HBMTranslatedIdealCounting HBMTranslatedHeckeAbsolute
  HBMTranslatedHeckeEuler HBMTranslatedHeckePositivity HBMTranslatedHeckePrimeLogDerivative
open scoped Classical nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

abbrev Power (K : Type*) [Field K] [NumberField K] := PrimeIdeals K×ℕ
def height (v : Power K) : ℕ := norm K v.1.val^(v.2+1)
def coefficient (a : PrimeIdeals K→ℂ) (v : Power K) : ℂ :=
  (Real.log (norm K v.1.val):ℂ)*(a v.1)^(v.2+1)
def value (a : PrimeIdeals K→ℂ) (s : ℂ) (v : Power K) : ℂ := coefficient a v*(height v:ℂ)^(-s)

theorem height_pos (v : Power K) : 0<height v := pow_pos (positive v.1.val) _

theorem powers (n k : ℕ) (s : ℂ) : ((n^k:ℕ):ℂ)^s=((n:ℂ)^s)^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,Nat.cast_mul,natCast_mul_natCast_cpow,ih,pow_succ]

theorem expand (a : PrimeIdeals K→ℂ) (s : ℂ) (v : Power K) :
    value a s v=(Real.log (norm K v.1.val):ℂ)*localTerm a s v.1^(v.2+1) := by
  unfold value coefficient height localTerm
  rw [powers,mul_pow];ring

theorem mass (a : PrimeIdeals K→ℂ) (un : ∀ P,‖a P‖≤1) {s : ℂ} (hs : 1<s.re) :
    Summable fun v => ‖value a s v‖ := by
  let u:=(1+s.re)/2
  let δ:=s.re-u
  have up : 1<u := by dsimp [u];linarith
  have dp : 0<δ := by dsimp [δ,u];linarith
  let b (P : PrimeIdeals K) := δ⁻¹*(norm K P.val:ℝ)^(-u)
  have bs : Summable b := ((summable_ideals K up).subtype (fun I : NZ K => I.val.IsMaximal)).mul_left _
  let c (n : ℕ) := (1/2:ℝ)^n
  have cs : Summable c := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have big := bs.mul_of_nonneg cs (fun x => by dsimp [b];positivity) (fun n => by dsimp [c];positivity)
  apply big.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro v;rcases v with ⟨P,j⟩
  let n:=norm K P.val
  have np : 0<(n:ℝ) := by exact_mod_cast positive P.val
  have n1 : (1:ℝ)<n := by exact_mod_cast norm_gt_one P
  have a1 : ‖localTerm a s P‖≤1/2 := half a un hs.le P
  have ob : Real.log (n:ℝ)*‖localTerm a s P‖≤δ⁻¹*(n:ℝ)^(-u) := by
    calc
      _ ≤ ((n:ℝ)^δ/δ)*(n:ℝ)^(-s.re) := mul_le_mul (Real.log_natCast_le_rpow_div n dp)
        (factor_bound a un s P) (norm_nonneg _) (by positivity)
      _ = _ := by rw [div_mul_eq_mul_div,←Real.rpow_add np,show δ+-s.re= -u by dsimp [δ];ring];ring
  rw [expand,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg n1.le),pow_succ']
  exact (mul_assoc _ _ _).symm.trans_le (mul_le_mul ob (pow_le_pow_left₀ (norm_nonneg _) a1 j) (by positivity) (by positivity))

theorem series (a : PrimeIdeals K→ℂ) (un : ∀ P,‖a P‖≤1) {s : ℂ} (hs : 1<s.re) :
    -logDeriv (productValue a) s=∑' v,value a s v := by
  rw [(derivative a un hs).2,(mass a un hs).of_norm.tsum_prod]
  apply tsum_congr;intro P
  have h:=half a un hs.le P
  have lt : ‖localTerm a s P‖<1 := by linarith
  simp_rw [expand,pow_succ']
  change _=∑' j,(Real.log (norm K P.val):ℂ)*(localTerm a s P*(localTerm a s P)^j)
  rw [tsum_mul_left,tsum_mul_left,tsum_geometric_of_norm_lt_one lt]
  unfold term;ring

#print axioms mass
#print axioms series
end ThreeCubesResearch.HBMTranslatedHeckeVonMangoldt
