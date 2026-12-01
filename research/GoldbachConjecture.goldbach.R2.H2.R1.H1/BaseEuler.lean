import ConvolutionTail
import Mathlib.NumberTheory.EulerProduct.Basic

/-! An elementary lower bound for every finite Euler product of the signed
base kernel. Omitting the composite index 4 from a telescoping product
gives the fixed margin 9/8. -/
namespace OMA.GoldbachMainTerm
open Finset Filter
open scoped Topology

noncomputable def oddFactor (p : ℕ) : ℝ := 1 - (1/((p:ℝ)-1))^2

private theorem oddFactor_nonneg {p : ℕ} (hp : 3 ≤ p) : 0 ≤ oddFactor p := by
  have hr : (3:ℝ) ≤ p := by exact_mod_cast hp
  unfold oddFactor
  have ha : 0 ≤ 1/((p:ℝ)-1) := by apply div_nonneg <;> linarith
  have hb : 1/((p:ℝ)-1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  nlinarith [mul_nonneg ha (sub_nonneg.mpr hb)]

private theorem all_factors_telescope {N : ℕ} (hN : 3 ≤ N) :
    ∏ p ∈ Icc 3 N, oddFactor p = (N:ℝ)/(2*((N:ℝ)-1)) := by
  induction N, hN using Nat.le_induction with
  | base => norm_num [oddFactor]
  | succ n hn ih =>
    rw [prod_Icc_succ_top (by omega) _,ih]
    have h : (3:ℝ) ≤ n := by exact_mod_cast hn
    simp only [oddFactor,Nat.cast_add,Nat.cast_one]
    rw [add_sub_cancel_right]
    field_simp [show (n:ℝ)-1≠0 by linarith,show (n:ℝ)≠0 by linarith]
    ring

theorem finite_odd_euler_lower (S : Finset ℕ) (hS : ∀ p ∈ S,p.Prime ∧ 3 ≤ p) :
    (9/8:ℝ) ≤ 2*∏ p ∈ S,oddFactor p := by
  let N := max 4 (S.sup id)
  have hN : 4 ≤ N := le_max_left ..
  have hs : insert 4 S ⊆ Icc 3 N := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact mem_Icc.mpr ⟨by decide,hN⟩
    · exact mem_Icc.mpr ⟨(hS p hp).2,(le_sup (f:=id) hp).trans (le_max_right ..)⟩
  have h4 : 4 ∉ S := by
    intro h
    have hp := (hS _ h).1
    norm_num at hp
  have hh := prod_le_prod_of_subset_of_le_one hs
    (fun p hp => oddFactor_nonneg (mem_Icc.mp hp).1)
    (fun p _ _ => by unfold oddFactor; linarith [sq_nonneg (1/((p:ℝ)-1))])
  rw [prod_insert h4,all_factors_telescope (by omega)] at hh
  have hr : (4:ℝ) ≤ N := by exact_mod_cast hN
  have hhalf : (1/2:ℝ) ≤ (N:ℝ)/(2*((N:ℝ)-1)) := (le_div_iff₀ (by linarith)).mpr (by linarith)
  have hf : oddFactor 4=8/9 := by norm_num [oddFactor]
  rw [hf] at hh
  linarith

theorem base_kernel_local {p : ℕ} (hp : p.Prime) :
    HasSum (fun k : ℕ => tailKernel 2 (p^k))
      (if p=2 then 2 else oddFactor p) := by
  have hpp : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hz : (0:ℝ) < p := by linarith
  have hgeo := hasSum_geometric_of_lt_one (inv_nonneg.mpr hz.le) ((inv_lt_one₀ hz).mpr hpp)
  have ht : HasSum (fun k : ℕ => tailKernel 2 (p^(k+1)))
      ((tailFactor 2 p*(p:ℝ)⁻¹)*(1-(p:ℝ)⁻¹)⁻¹) := by
    apply (hgeo.mul_left (tailFactor 2 p*(p:ℝ)⁻¹)).congr_fun
    intro k
    rw [tailKernel_prime_power _ hp,pow_succ]
    ring
  rw [← hasSum_nat_add_iff' 1]
  convert ht using 1 <;> try rfl
  simp only [sum_range_one,pow_zero,(tailKernel_mult _).1]
  by_cases he : p=2
  · subst p
    norm_num [tailFactor]
  · have hnd : ¬p ∣ 2 := by
      intro hd
      exact he ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
    simp only [he,if_false,oddFactor,tailFactor,hnd,Nat.totient_prime hp,Nat.cast_sub hp.one_le,Nat.cast_one]
    field_simp
    ring

/-- The lower bound refers to the actual signed harmonic kernel. -/
theorem base_kernel_total_lower (hs : Summable (fun r : ℕ => ‖tailKernel 2 r‖)) :
    (9/8:ℝ) ≤ ∑' r : ℕ, tailKernel 2 r := by
  have hprod := EulerProduct.eulerProduct_hasProd (tailKernel_mult 2).1
    (fun {a b} h => (tailKernel_mult 2).2 h) hs ArithmeticFunction.map_zero
  apply ge_of_tendsto hprod
  let two : Nat.Primes := ⟨2,Nat.prime_two⟩
  filter_upwards [eventually_ge_atTop ({two} : Finset Nat.Primes)] with s hs'
  have htwo : two ∈ s := hs' (mem_singleton_self _)
  let T := s.erase two
  let S := T.image (fun p : Nat.Primes => (p:ℕ))
  have hp (p : ℕ) (hm : p ∈ S) : p.Prime ∧ 3 ≤ p := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hm
    refine ⟨q.prop,?_⟩
    have hne : (q:ℕ) ≠ 2 := fun e => (mem_erase.mp hq).1 (Subtype.ext e)
    have := q.prop.two_le
    omega
  change (9/8:ℝ) ≤ ∏ p ∈ s, ∑' k : ℕ, tailKernel 2 ((p:ℕ)^k)
  have htf : (∑' k : ℕ, tailKernel 2 ((two:ℕ)^k)) = 2 := by
    simpa [two] using (base_kernel_local Nat.prime_two).tsum_eq
  rw [← mul_prod_erase s _ htwo,htf]
  have hrest : (∏ p ∈ s.erase two, ∑' k : ℕ, tailKernel 2 ((p:ℕ)^k)) = ∏ p ∈ S,oddFactor p := by
    dsimp only [S,T]
    rw [prod_image (by intro i _ j _ he; exact Subtype.ext he)]
    apply prod_congr rfl
    intro q hq
    have hne : (q:ℕ) ≠ 2 := fun e => (mem_erase.mp hq).1 (Subtype.ext e)
    simp [(base_kernel_local q.prop).tsum_eq,hne]
  rw [hrest]
  exact finite_odd_euler_lower S hp

#print axioms finite_odd_euler_lower
#print axioms base_kernel_total_lower
end OMA.GoldbachMainTerm
