import HBMTranslatedPointIdeals
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-! Möbius removal of coordinate primitivity and the geometric estimate
on the large-common-divisor tail in Heath-Brown and Moroz, §2. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedPrimitive
open scoped Classical ArithmeticFunction.Moebius
open Finset HBMTranslatedDyadic HBMTranslatedCompositeIncidence
open ArithmeticFunction

theorem primitive_sum (points : Finset (ℤ×ℤ)) (B : ℕ)
    (bounded : ∀ w∈points,0<w.2.natAbs ∧ w.2.natAbs≤B) (weight : ℤ×ℤ → ℤ) :
    ∑ w ∈ points.filter (fun w => w.1.natAbs.Coprime w.2.natAbs),weight w =
      ∑ g ∈ Icc 1 B,μ g*(∑ w ∈ points.filter (both g),weight w) := by
  have dirichlet (n : ℕ) : ∑ g ∈ n.divisors,μ g = if n=1 then 1 else 0 := by
    rw [←coe_mul_zeta_apply,moebius_mul_coe_zeta,one_apply]
  have at_point (w : ℤ×ℤ) (hw : w∈points) :
      ∑ g ∈ Icc 1 B,(if both g w then μ g else 0)=if w.1.natAbs.Coprime w.2.natAbs then 1 else 0 := by
    let n := Nat.gcd w.1.natAbs w.2.natAbs
    have hy := bounded w hw
    have nz : n≠0 := (Nat.gcd_pos_of_pos_right _ hy.1).ne'
    have nb : n≤B := (Nat.le_of_dvd hy.1 (Nat.gcd_dvd_right ..)).trans hy.2
    have set : (Icc 1 B).filter (fun g => both g w)=n.divisors := by
      ext g
      simp only [mem_filter,mem_Icc,Nat.mem_divisors]
      have dv : both g w ↔ g∣n := by
        simp only [both,←Int.natAbs_dvd_natAbs,Int.natAbs_natCast,Nat.dvd_gcd_iff,n]
      exact ⟨fun h => ⟨dv.1 h.2,nz⟩,fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 (Nat.pos_of_ne_zero nz),
        (Nat.le_of_dvd (Nat.pos_of_ne_zero nz) h.1).trans nb⟩,dv.2 h.1⟩⟩
    rw [←sum_filter,set,dirichlet]
  simp_rw [sum_filter,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro w hw
  have e := congrArg (fun v : ℤ => v*weight w) (at_point w hw)
  rw [sum_mul] at e
  simpa only [ite_mul,one_mul,zero_mul,mul_ite,mul_zero] using e.symm

theorem axis_multiples (B : ℕ) {g : ℕ} (gp : 0<g) :
    ((axis B).filter (fun z => (g:ℤ)∣z)).card≤2*(B/g) := by
  let sub := (axis B).filter (fun z => (g:ℤ)∣z)
  let red (z : ℤ) := z/(g:ℤ)
  have recover {z} (h : z∈sub) : (g:ℤ)*red z=z := Int.mul_ediv_cancel' (mem_filter.1 h).2
  have into {z} (h : z∈sub) : red z∈axis (B/g) := by
    have eq := recover h
    have hz := (axis_iff _).1 (mem_filter.1 h).1
    have mag := congrArg Int.natAbs eq
    simp only [Int.natAbs_mul,Int.natAbs_natCast] at mag
    refine (axis_iff _).2 ⟨fun he => hz.1 (by rwa [he,mul_zero,eq_comm] at eq),?_⟩
    exact (Nat.le_div_iff_mul_le gp).2 (by simpa [Nat.mul_comm,gp] using mag.le.trans hz.2)
  have cnt (b : ℕ) : (axis b).card≤2*b := by
    unfold axis
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add (card_image_le) (card_image_le)).trans
    simp [two_mul]
  apply (card_le_card_of_injOn red (fun _ h => into h) (fun x hx y hy eq =>
    (recover hx).symm.trans ((congrArg (fun z : ℤ => (g:ℤ)*z) eq).trans (recover hy)))).trans (cnt _)

theorem coordinate_pairs {B g : ℕ} (gp : 0<g) (points : Finset (ℤ×ℤ))
    (bounded : points ⊆ axis B ×ˢ axis B) :
    (points.filter (both g)).card≤(2*(B/g))^2 := by
  let row := (axis B).filter (fun z => (g:ℤ)∣z)
  have sub : points.filter (both g) ⊆ row ×ˢ row := by
    intro w hw
    obtain ⟨hm,hx,hy⟩ := mem_filter.1 hw
    obtain ⟨xl,yl⟩ := mem_product.1 (bounded hm)
    exact mem_product.2 ⟨mem_filter.2 ⟨xl,hx⟩,mem_filter.2 ⟨yl,hy⟩⟩
  apply (card_le_card sub).trans
  rw [card_product,←sq]
  exact Nat.pow_le_pow_left (axis_multiples B gp) _

theorem inverse_square_tail {D B : ℕ} (dp : 0<D) :
    ∑ j ∈ Ico D B,1/((j:ℝ)+1)^2 ≤ 1/(D:ℝ) := by
  by_cases e : D≤B
  · have each (j : ℕ) (hj : j∈Ico D B) :
        1/((j:ℝ)+1)^2≤1/(j:ℝ)-1/((j:ℝ)+1) := by
      have h : (0:ℝ)<j := by exact_mod_cast lt_of_lt_of_le dp (mem_Ico.1 hj).1
      field_simp
      linarith
    calc
      _ ≤ ∑ j ∈ Ico D B,(1/(j:ℝ)-1/((j:ℝ)+1)) := sum_le_sum each
      _ = 1/(D:ℝ)-1/(B:ℝ) := by
        simp only [←Nat.cast_succ]
        rw [sum_Ico_eq_sub _ e,sum_range_sub',sum_range_sub']
        ring
      _ ≤ _ := sub_le_self _ (by positivity)
  · simp [Nat.le_of_not_ge e]

/-- For signed nonzero coordinates the geometric part of the absolute
large-gcd contribution is at most 4B²/D, uniformly in the finite subset. -/
theorem large_tail {D B : ℕ} (dp : 0<D) (points : Finset (ℤ×ℤ))
    (bounded : points ⊆ axis B ×ˢ axis B) (weight : ℤ×ℤ → ℝ) (H : ℝ) (nn : 0≤H)
    (major : ∀ w∈points,weight w≤H) :
    ∑ j ∈ Ico D B,(∑ w ∈ points.filter (both (j+1)),weight w) ≤
      H*4*(B:ℝ)^2/D := by
  calc
    _ ≤ ∑ j ∈ Ico D B,(H*4*(B:ℝ)^2)*(1/((j:ℝ)+1)^2) := by
      apply sum_le_sum
      intro j _
      let sub := points.filter (both (j+1))
      have cnt : (sub.card:ℝ)≤(2*((B/(j+1):ℕ):ℝ))^2 := by
        exact_mod_cast coordinate_pairs (g:=j+1) (Nat.succ_pos _) points bounded
      have frac : ((B/(j+1):ℕ):ℝ)≤(B:ℝ)/((j:ℝ)+1) := by
        apply (le_div_iff₀ (by positivity)).2
        exact_mod_cast Nat.div_mul_le_self B (j+1)
      calc
        _ ≤ ∑ _w ∈ sub,H := sum_le_sum (fun w h => major w (mem_filter.1 h).1)
        _ = H*(sub.card:ℝ) := by simp [mul_comm]
        _ ≤ H*(2*((B/(j+1):ℕ):ℝ))^2 := mul_le_mul_of_nonneg_left cnt nn
        _ ≤ H*(2*((B:ℝ)/((j:ℝ)+1)))^2 := by gcongr
        _ = _ := by rw [mul_pow,div_pow]; ring
    _ = (H*4*(B:ℝ)^2)*∑ j ∈ Ico D B,1/((j:ℝ)+1)^2 := (mul_sum ..).symm
    _ ≤ _ := by
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (inverse_square_tail (B:=B) dp)
        (by positivity : 0≤H*4*(B:ℝ)^2)
#print axioms primitive_sum
#print axioms large_tail
end ThreeCubesResearch.HBMTranslatedPrimitive
