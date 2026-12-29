import Dec28XSTriCoefficient

/-! Uniform control of the higher terms in differences with arbitrary steps divisible by three. -/
namespace ThreeCubesResearch.MixedDiff

open Polynomial XS.Tri

noncomputable def jet (P : ℤ[X]) (j : ℕ) : ℤ := (derivative^[j] P).eval 0

noncomputable def jump (P : ℤ[X]) (h : ℤ) := P.comp (X+C h)-P

theorem jet_eq (P : ℤ[X]) (i : ℕ) : jet P i = i.factorial*P.coeff i := by
  rw [jet,←coeff_zero_eq_eval_zero,coeff_iterate_derivative]
  simp only [zero_add,Nat.descFactorial_self,nsmul_eq_mul]

theorem jet_jump (P : ℤ[X]) (h : ℤ) (i : ℕ) :
    jet (jump P h) i = (derivative^[i] P).eval h - (derivative^[i] P).eval 0 := by
  have he : derivative^[i] (jump P h) = jump (derivative^[i] P) h := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
      simp [jump,derivative_comp]
  rw [jet,he]
  simp [jump]

lemma tail_term {k a e : ℕ} {h b : ℤ} (hk : 2 ≤ k)
    (hb : (3:ℤ)^a ∣ k.factorial*b) (he : 0 < e) (hh : (3:ℤ)^e ∣ h) :
    (3:ℤ)^(a+e+1) ∣ b*h^k := by
  obtain ⟨r,m,hm,hu⟩ := order_three (n:=(k.factorial:ℤ)) (by positivity)
  have hv : r ≤ padicValNat 3 k.factorial := by
    apply (padicValNat_dvd_iff_le (Nat.factorial_ne_zero k)).mp
    exact_mod_cast (show (3:ℤ)^r ∣ k.factorial from ⟨m,hm⟩)
  have hs := sub_one_mul_padicValNat_factorial_lt_of_ne_zero 3
    (show k ≠ 0 by omega)
  have hr : r+2 ≤ k := by omega
  rw [hm,mul_right_comm,mul_comm] at hb
  have hb' := cancel_pow hu hb
  have he' : r+(e+1) ≤ e*k := by
    nlinarith only [he,hk,hr]
  have hl : (3:ℤ)^(r+(e+1)) ∣ h^k :=
    (pow_dvd_pow _ he').trans (by rw [pow_mul]; exact pow_dvd_pow_of_dvd hh _)
  obtain ⟨l,hl⟩ := hl
  obtain ⟨t,ht⟩ := hb'
  refine ⟨t*l,?_⟩
  rw [hl,pow_add _ r]
  linear_combination (3:ℤ)^(e+1)*l*ht

theorem first_order {a e : ℕ} {h : ℤ} (he : 0 < e) (hh : (3:ℤ)^e ∣ h)
    (P : ℤ[X]) (hp : ∀ k : ℕ, 2 ≤ k → (3:ℤ)^a ∣ jet P k) :
    (3:ℤ)^(a+e+1) ∣ P.eval h - P.eval 0 - h*jet P 1 := by
  rw [eval_eq_sum_range' (n:=2+P.natDegree) (by omega),Finset.sum_range_add]
  have hb : (3:ℤ)^(a+e+1) ∣ ∑ k ∈ Finset.range P.natDegree, P.coeff (2+k)*h^(2+k) := by
    apply Finset.dvd_sum
    intro i _
    apply tail_term (by omega) _ he hh
    rw [←jet_eq]
    exact hp _ (by omega)
  convert hb using 1
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,pow_zero,zero_add,
    pow_one,jet_eq,Nat.factorial_one,Nat.cast_one,one_mul,mul_one,coeff_zero_eq_eval_zero]
  ring

theorem jump_jet {a e : ℕ} {h : ℤ} (he : 0 < e) (hh : (3:ℤ)^e ∣ h)
    (P : ℤ[X]) (j : ℕ) (hp : ∀ k : ℕ, j+2 ≤ k → (3:ℤ)^a ∣ jet P k) :
    (3:ℤ)^(a+e+1) ∣ jet (jump P h) j - h*jet P (j+1) := by
  rw [jet_jump]
  have hjet (i) : jet (derivative^[j] P) i = jet P (j+i) := by
    rw [jet,jet,add_comm j i,Function.iterate_add_apply]
  rw [←hjet 1]
  exact first_order he hh _ (fun k hk => by rw [hjet]; exact hp _ (by omega))

#print axioms jump_jet
#print axioms jet_jump
#print axioms tail_term

end ThreeCubesResearch.MixedDiff
