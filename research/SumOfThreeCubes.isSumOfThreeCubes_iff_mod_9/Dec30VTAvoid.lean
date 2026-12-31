import Dec30VTThin
import Mathlib.Data.Nat.ChineseRemainder

/-! Sparse sets obtained by forbidding a residue chosen separately at each detecting prime. -/
noncomputable section
namespace ThreeCubesResearch.VT.Ban

open CubeDetect Finset Filter Topology Bridge.Reflect
open scoped Classical

set_option maxHeartbeats 2000000

variable {m : ℤ} {P : ℕ → Prop}

def Avoid (m : ℤ) (P : ℕ → Prop) :=
  ∀ p : ℕ, Detect 3 m p → ∃ x : ZMod p, ∀ n : ℕ, P n → (n:ZMod p)≠x

theorem translate (h : Noncube m) (z : Avoid m P) {ε : ℝ} (e : 0<ε) :
    ∃ M k : ℕ, 0<M ∧ k<M ∧ (M.totient:ℝ)≤ε*M ∧
      ∀ n : ℕ, P n → M.Coprime (n+k) := by
  obtain ⟨S,y,l⟩ := large h (-Real.log ε)
  let M := ∏ p∈S, p
  have u : 0<M := prod_pos (fun p i => (y p i).1.pos)
  have v : (M.totient:ℝ)≤ε*M := by
    have a (p : ℕ) (i : p ∈ S) : 1-(1:ℝ)/p ≤ Real.exp (-(1/(p:ℝ))) :=
      le_trans (by linarith) (Real.add_one_le_exp _)
    have b (p : ℕ) (i : p ∈ S) : 0≤ 1-(1:ℝ)/p :=
      sub_nonneg.mpr (div_le_self (by positivity) (by exact_mod_cast (y p i).1.one_le))
    unfold M
    rw [Bridge.Reflect.ratio (fun p i => (y p i).1),Nat.cast_prod,mul_comm ε]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans (prod_le_prod b a)
    rw [←Real.exp_sum,sum_neg_distrib,←Real.le_log_iff_exp_le e]
    linarith only [l]
  choose! r c using z
  have nz (p) (i : p∈S) : id p≠0 := (y p i).1.ne_zero
  have cp : (S:Set ℕ).Pairwise (Function.onFun Nat.Coprime id) := by
    intro p i q j k
    exact (Nat.coprime_primes (y p i).1 (y q j).1).mpr k
  obtain ⟨a,b⟩ := Nat.chineseRemainderOfFinset (fun p => (-r p).val) id S nz cp
  refine ⟨M,a%M,u,Nat.mod_lt _ u,v,?_⟩
  intro n t
  apply Nat.coprime_prod_left_iff.mpr
  intro p i
  have hp := (y p i).1
  let : NeZero p := ⟨hp.ne_zero⟩
  have l : p∣M := dvd_prod_of_mem id i
  have s : ((a%M:ℕ):ZMod p)= -r p := by
    rw [show ((a%M:ℕ):ZMod p)=(a:ZMod p) from
      (ZMod.natCast_eq_natCast_iff ..).mpr ((Nat.mod_modEq a M).of_dvd l),
      show (a:ZMod p)=((-r p).val:ZMod p) from
        (ZMod.natCast_eq_natCast_iff ..).mpr (b p i),ZMod.natCast_zmod_val]
  apply hp.coprime_iff_not_dvd.mpr
  intro d
  have q := (ZMod.natCast_eq_zero_iff _ _).mpr d
  rw [Nat.cast_add,s,←sub_eq_add_neg,sub_eq_zero] at q
  exact c p (y p i) n t q

theorem Avoid.zero (z : Avoid m P) (v : Noncube m) : Tendsto (freq P) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε h
  obtain ⟨M,k,i,j,b,u⟩ := translate v z (show 0<ε/4 by positivity)
  filter_upwards [eventually_ge_atTop (M+k)] with N g
  have l : (0:ℝ)<N := by exact_mod_cast (show (0:ℕ)<N by omega)
  have y := shift (Q:=M.Coprime) u N
  have c : (M:ℝ)*(((N+k)/M+1:ℕ):ℝ)≤3*N := by
    exact_mod_cast (show M*((N+k)/M+1)≤3*N by
      have := Nat.mul_div_le (N+k) M
      rw [mul_add,mul_one]
      omega)
  have d : ((bin P N).card:ℝ)≤ (M.totient:ℝ)*(((N+k)/M+1:ℕ):ℝ) := by
    exact_mod_cast y.trans (count i (fun n (s : M.Coprime n) => s) (N+k))
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (freq_nonneg _ _),freq,div_lt_iff₀ l]
  apply lt_of_le_of_lt (d.trans (mul_le_mul_of_nonneg_right b (by positivity)))
  rw [mul_assoc]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left c (by positivity))
  nlinarith [mul_pos h l]

#print axioms translate
#print axioms Avoid.zero

end ThreeCubesResearch.VT.Ban
end
