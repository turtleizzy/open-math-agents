import HBMTranslatedHeckeOmitted
import HBMTranslatedHeckeDegreeOneMertens
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Explicit square-root bound for the effect of an exponentially
bounded modulus in the logarithmic distance to the Euler boundary. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeModulusLoss
open NumberField Finset HBMTranslatedIdealCounting HBMTranslatedHeckeEuler
  HBMTranslatedHeckeOmitted HBMTranslatedHeckeMertens HBMTranslatedHeckeDegreeOneMertens
open scoped nonZeroDivisors Classical
variable {K : Type*} [Field K] [NumberField K]

def visible (Q : NZ K) (x : ℝ) := ∑' P : First K,
  if P.val.val.val⊔Q.val=⊤ then power x P.val else 0

theorem missing (Q : NZ K) {x : ℝ} (hx : 1<x) :
    0≤(∑' P : First K,power x P.val)-visible Q x ∧
    (∑' P : First K,power x P.val)-visible Q x ≤∑ P∈excluded Q,power x P := by
  let yes (P : First K) := if P.val.val.val⊔Q.val=⊤ then power x P.val else 0
  let no (P : First K) := if P.val.val.val⊔Q.val=⊤ then 0 else power x P.val
  have abs : Summable (fun P : First K => power x P.val) :=
    ((HBMTranslatedHeckeAbsolute.summable_ideals K hx).subtype (fun I : NZ K => I.val.IsMaximal)).subtype _
  have absy : Summable yes := abs.of_nonneg_of_le (fun P => by dsimp [yes];split <;> simp [power,Real.rpow_nonneg])
    (fun P => by dsimp [yes];split <;> simp [power,Real.rpow_nonneg])
  have absn : Summable no := abs.of_nonneg_of_le (fun P => by dsimp [no];split <;> simp [power,Real.rpow_nonneg])
    (fun P => by dsimp [no];split <;> simp [power,Real.rpow_nonneg])
  have add : (∑' P,yes P)+(∑' P,no P)=∑' P : First K,power x P.val := by
    rw [←absy.tsum_add absn];apply tsum_congr;intro P;dsimp [yes,no];split <;> simp
  change 0≤_ - (∑' P,yes P) ∧ _ - (∑' P,yes P) ≤ _
  rw [←add,add_sub_cancel_left]
  refine ⟨tsum_nonneg (fun P => by dsimp [no];split <;> simp [power,Real.rpow_nonneg]),?_⟩
  let V := (excluded Q).subtype (fun P => (norm K P.val).Prime)
  rw [tsum_eq_sum (s:=V) (fun P hp => by
    dsimp [no];apply if_pos;by_contra bad;apply hp;simpa [V] using (all_bad Q P.val bad))]
  have sub : V.image Subtype.val⊆excluded Q := by
    rintro P hp;obtain ⟨P,inV,rfl⟩ := mem_image.1 hp;exact Finset.mem_subtype.1 inV
  calc
    _ ≤ ∑ P∈V,power x P.val := sum_le_sum fun P _ => by dsimp [no];split <;> simp [power,Real.rpow_nonneg]
    _ = ∑ P∈V.image Subtype.val,power x P := (sum_image (f:=power x) Subtype.val_injective.injOn).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun P _ _ => (control P hx.le).1)

theorem root_loss (K : Type*) [Field K] [NumberField K] {A : ℝ} (ha : 0≤A) :
    ∃ B : ℝ,0≤B ∧ ∀ (Q : NZ K) (H x : ℝ),1≤H → 1≤x → (norm K Q:ℝ)≤Real.exp (A*H) →
      (∑ P∈excluded Q,power x P)≤B*Real.sqrt H := by
  obtain ⟨C,cn,loss⟩ := HBMTranslatedHeckeOmitted.loss K
  have l2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨6*C+A/Real.log 2,by positivity,?_⟩
  intro Q H x hh hx qq
  have h0 : 0≤H := by linarith
  have h1 : 1≤Real.sqrt H := by rwa [Real.one_le_sqrt]
  let R := ⌈Real.sqrt H⌉₊
  have lr : Real.sqrt H≤(R:ℝ) := Nat.le_ceil _
  have ur : (R:ℝ)<Real.sqrt H+1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have rp : 0<R := by exact_mod_cast (show (0:ℝ)<R by linarith)
  have ln : ((Nat.log 2 (norm K Q):ℕ):ℝ)≤(A*H)/Real.log 2 := by
    apply (le_div_iff₀ l2).2
    have l : (2:ℝ)^(Nat.log 2 (norm K Q))≤(norm K Q:ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (positive Q).ne'
    have e := Real.log_le_log (by positivity) (l.trans qq)
    rwa [Real.log_pow,Real.log_exp] at e
  apply (loss Q R rp x hx).trans
  have j : ((Nat.log 2 R:ℕ):ℝ)≤R := by exact_mod_cast Nat.log_le_self 2 R
  have term : (Nat.log 2 (norm K Q):ℝ)/R≤(A/Real.log 2)*Real.sqrt H := by
    apply (div_le_iff₀ (by exact_mod_cast rp : (0:ℝ)<R)).2
    refine ln.trans ?_
    calc
      A*H/Real.log 2 = (A/Real.log 2)*Real.sqrt H*Real.sqrt H := by rw [mul_assoc,Real.mul_self_sqrt h0];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left lr (by positivity)
  linarith [mul_le_mul_of_nonneg_left (show ((Nat.log 2 R:ℕ):ℝ)+1≤3*Real.sqrt H by linarith) (show 0≤2*C by positivity)]

#print axioms root_loss
end ThreeCubesResearch.HBMTranslatedHeckeModulusLoss
