import HBMTranslatedHighRangeSaving

/-! Summing the dyadic Fourier budgets across the whole large-denominator
range, including a varying upper endpoint and arbitrarily small lower
endpoint. This is the high-q summation in Heath-Brown (2001), §13. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedDyadicEnergies
open Finset HBMTranslatedHighDenominator

def tauMax (B : ℕ) := (Icc 1 B).sup fun n : ℕ => n.divisors.card

private theorem cap_top {u v : ℕ} (h : u≤v) : cap (2^u)≤tauMax (2^(v+1)) := by
  apply Finset.sup_le
  intro q hq
  apply le_sup (f:=fun n : ℕ => n.divisors.card)
  have lo := mem_Icc.1 hq
  refine mem_Icc.2 ⟨(Nat.pow_pos (by decide : 0<2)).trans_le lo.1,lo.2.trans ?_⟩
  rw [pow_succ,mul_comm]
  gcongr;decide

private theorem cap_sqrt (j : ℕ) : (cap (2^j):ℝ)≤32*(Real.sqrt 2)^j := by
  let s := Icc (2^j) (2*2^j)
  have non : s.Nonempty := ⟨2^j,mem_Icc.2 ⟨le_rfl,by omega⟩⟩
  obtain ⟨q,hq,eq⟩ := exists_mem_eq_sup s non (fun n : ℕ => n.divisors.card)
  have h : (q.divisors.card:ℝ)^2≤256*(q:ℝ) := by
    exact_mod_cast HBMTranslatedDivisorBound.tau_pow (k:=2) ((Nat.pow_pos (by decide : 0<2)).trans_le (mem_Icc.1 hq).1).ne' (by decide)
  have hb : (q:ℝ)≤2*(2:ℝ)^j := by exact_mod_cast (mem_Icc.1 hq).2
  have sq : ((Real.sqrt 2)^j)^2=(2:ℝ)^j := by rw [←pow_mul,Nat.mul_comm,pow_mul,Real.sq_sqrt (by norm_num)]
  change ((s.sup _ : ℕ):ℝ)≤_
  rw [eq]
  apply (sq_le_sq₀ (by positivity) (by positivity)).1
  rw [mul_pow,sq]
  nlinarith [show (0:ℝ)≤2^j by positivity]

private theorem geom_down {u v : ℕ} (uv : u≤v) :
    ∑ j ∈ Icc u v,((Real.sqrt 2)⁻¹)^j≤4*((Real.sqrt 2)⁻¹)^u := by
  let r := (Real.sqrt 2)⁻¹
  have pos : 0<Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have sq := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  have hr : r≤3/4 := (inv_le_comm₀ pos (by norm_num : (0:ℝ)<3/4)).2 (by norm_num; nlinarith)
  have rp : 0≤r := inv_nonneg.2 pos.le
  have e := geom_sum_Ico_mul_neg r (Nat.le_succ_of_le uv)
  rw [Nat.succ_eq_add_one,Finset.Ico_add_one_right_eq_Icc] at e
  change ∑ j ∈ Icc u v,r^j≤4*r^u
  have h : (∑ j ∈ Icc u v,r^j)*(1/4)≤(∑ j ∈ Icc u v,r^j)*(1-r) :=
    mul_le_mul_of_nonneg_left (by linarith) (sum_nonneg fun _ _ => pow_nonneg rp _)
  rw [e] at h
  linarith [pow_nonneg rp (v+1)]

private theorem geom_up {u v : ℕ} (uv : u≤v) {r : ℝ} (hr : 2≤r) :
    ∑ j ∈ Icc u v,r^j≤2*r^v := by
  have e := geom_sum_Ico_mul r (Nat.le_succ_of_le uv)
  rw [Nat.succ_eq_add_one,Finset.Ico_add_one_right_eq_Icc,pow_succ] at e
  have pos : 0≤r := by linarith
  have h : (∑ j ∈ Icc u v,r^j)*(r-1)≤(2*r^v)*(r-1) := by
    rw [e]
    nlinarith [pow_nonneg pos u,mul_nonneg (pow_nonneg pos v) (show 0≤r-2 by linarith)]
  exact (mul_le_mul_iff_of_pos_right (by linarith : 0<r-1)).1 h

theorem dyadic_sum {u v : ℕ} (uv : u≤v) (S : ℕ) :
    (∑ j ∈ Icc u v,(cap (2^j):ℝ)*((S:ℝ)^3/(2:ℝ)^j+144*(2:ℝ)^j*S^2+9216*((2:ℝ)^j)^3)) ≤
      128*(S:ℝ)^3/(Real.sqrt 2)^u+
      (tauMax (2^(v+1)):ℝ)*(288*(2:ℝ)^v*S^2+18432*((2:ℝ)^v)^3) := by
  let M : ℝ := tauMax (2^(v+1))
  let r := (Real.sqrt 2)⁻¹
  have mp : 0≤M := Nat.cast_nonneg _
  have first (j : ℕ) : (cap (2^j):ℝ)/(2:ℝ)^j≤32*r^j := by
    apply (div_le_div_of_nonneg_right (cap_sqrt j) (by positivity)).trans_eq
    have nr := (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)).ne'
    have eq : (2:ℝ)^j=(Real.sqrt 2)^j*(Real.sqrt 2)^j := by
      rw [←mul_pow];simp
    rw [eq];dsimp only [r];rw [inv_pow];field_simp
  have point (j) (hj : j∈Icc u v) : (cap (2^j):ℝ)*((S:ℝ)^3/(2:ℝ)^j+144*(2:ℝ)^j*S^2+9216*((2:ℝ)^j)^3) ≤
      (32*S^3)*r^j+(M*144*S^2)*(2:ℝ)^j+(M*9216)*(8:ℝ)^j := by
    have up : (cap (2^j):ℝ)≤M := by dsimp only [M];exact_mod_cast cap_top (mem_Icc.1 hj).2
    have p1 := mul_le_mul_of_nonneg_right (first j) (show 0≤(S:ℝ)^3 by positivity)
    have p2 := mul_le_mul_of_nonneg_right up (show 0≤144*(2:ℝ)^j*S^2 by positivity)
    have p3 := mul_le_mul_of_nonneg_right up (show 0≤9216*((2:ℝ)^j)^3 by positivity)
    have e8 : ((2:ℝ)^j)^3=(8:ℝ)^j := by rw [←pow_mul,Nat.mul_comm,pow_mul];norm_num
    rw [←e8]
    calc
      _ = (cap (2^j):ℝ)/(2:ℝ)^j*S^3 + (cap (2^j):ℝ)*(144*(2:ℝ)^j*S^2) + (cap (2^j):ℝ)*(9216*((2:ℝ)^j)^3) := by ring
      _ ≤ _ := add_le_add (add_le_add p1 p2) p3
      _ = _ := by ring
  apply (sum_le_sum point).trans
  simp only [sum_add_distrib,←mul_sum]
  have a := mul_le_mul_of_nonneg_left (geom_down uv) (show 0≤32*(S:ℝ)^3 by positivity)
  have b := mul_le_mul_of_nonneg_left (geom_up uv (r:=2) (by norm_num)) (show 0≤M*144*S^2 by positivity)
  have c := mul_le_mul_of_nonneg_left (geom_up uv (r:=8) (by norm_num)) (show 0≤M*9216 by positivity)
  have e8 : ((2:ℝ)^v)^3=(8:ℝ)^v := by rw [←pow_mul,Nat.mul_comm,pow_mul];norm_num
  rw [e8]
  calc
    _ ≤ _ := add_le_add (add_le_add a b) c
    _ = _ := by dsimp only [M,r];rw [inv_pow];ring
#print axioms dyadic_sum
end ThreeCubesResearch.HBMTranslatedDyadicEnergies
