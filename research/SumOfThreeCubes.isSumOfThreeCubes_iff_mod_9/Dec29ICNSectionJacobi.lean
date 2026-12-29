import Dec29ICNSectionRotate
import Dec26Image63Kernel

/-! Counting two nonzero cubes adding to one. -/
noncomputable section
namespace ThreeCubesResearch.ICN.Section
open Finset EisensteinResidual CubicJacobi PrimeImage QuadraticAlgebra
open scoped Classical

def isCubeUnit {K : Type*} [CommRing K] (a : K) : Prop :=
  a≠0 ∧ ∃ u : K, u^3=a

def pairs (p : ℕ) [NeZero p] :=
  (univ : Finset (ZMod p)).filter fun x => isCubeUnit x ∧ isCubeUnit (1-x)

variable {p : ℕ} [hp : Fact p.Prime] {χ : MulChar (ZMod p) Eis}

def mass (χ : MulChar (ZMod p) Eis) (x : ZMod p) :=
  (1:MulChar (ZMod p) Eis) x + χ x + χ⁻¹ x

theorem mass_formula (h : orderOf χ=3) (x : ZMod p) :
    mass χ x = if isCubeUnit x then 3 else 0 := by
  by_cases hx : x=0
  · simp [hx,mass,isCubeUnit,MulChar.map_zero]
  have u := isUnit_iff_ne_zero.mpr hx
  have i : χ⁻¹ x=(χ x)^2 := by
    apply mul_left_cancel₀ (u.map χ).ne_zero
    rw [←MulChar.mul_apply,mul_inv_cancel,MulChar.one_apply u,← pow_succ',char_cube h hx]
  unfold mass
  rw [i,MulChar.one_apply u]
  split
  · rename_i ht
    rw [(kernel_iff h hx).mpr ht.2]
    ring
  rename_i ht
  have hn : χ x - 1≠0 := sub_ne_zero.mpr fun hv => ht ⟨hx,(kernel_iff h hx).mp hv⟩
  apply mul_left_cancel₀ hn
  linear_combination char_cube h hx

theorem pairs_sum (h : orderOf χ=3) :
    ∑ x, mass χ x * mass χ (1-x) = ((pairs p).card:Eis)*9 := by
  calc
    _ = ∑ x : ZMod p, if isCubeUnit x ∧ isCubeUnit (1-x) then (9:Eis) else 0 := by
      apply sum_congr rfl
      intro x _
      rw [mass_formula h,mass_formula h]
      by_cases A : isCubeUnit x <;> by_cases B : isCubeUnit (1-x) <;> simp [A,B] <;> ring
    _ = _ := by rw [← sum_filter,sum_const,nsmul_eq_mul];rfl

private theorem expand (χ : MulChar (ZMod p) Eis) :
    ∑ x, mass χ x * mass χ (1-x) =
    jacobiSum (1 : MulChar (ZMod p) Eis) 1 + 2 * jacobiSum 1 χ +
    2 * jacobiSum 1 χ⁻¹ + 2 * jacobiSum χ χ⁻¹ + jacobiSum χ χ + jacobiSum χ⁻¹ χ⁻¹ := by
  simp only [mass,add_mul,mul_add,Finset.sum_add_distrib]
  change (jacobiSum 1 (1:MulChar (ZMod p) Eis)+jacobiSum χ 1+jacobiSum χ⁻¹ 1)+
      (jacobiSum 1 χ+jacobiSum χ χ+jacobiSum χ⁻¹ χ)+
      (jacobiSum 1 χ⁻¹+jacobiSum χ χ⁻¹+jacobiSum χ⁻¹ χ⁻¹) = _
  rw [jacobiSum_comm χ 1,jacobiSum_comm χ⁻¹ 1,jacobiSum_comm χ⁻¹ χ]
  ring

theorem pair_count (h : orderOf χ=3) :
    ((pairs p).card:ℤ)*9 = p - 8 + (2*(jacobiSum χ χ).re-(jacobiSum χ χ).im) := by
  have ne : χ≠1 := by intro q;rw [q,orderOf_one] at h;omega
  have mn : χ (-1)=1 := (kernel_iff h (neg_ne_zero.mpr one_ne_zero)).mpr ⟨-1,by ring⟩
  have eq := (pairs_sum h).symm.trans (expand χ)
  rw [jacobiSum_one_one,ZMod.card,jacobiSum_one_nontrivial ne,
    jacobiSum_one_nontrivial (inv_ne_one.mpr ne),jacobiSum_nontrivial_inv ne,mn,
    inverse,jacobiSum_ringHomComp] at eq
  let J := jacobiSum χ χ
  have tr : J+star J=((2*J.re-J.im:ℤ):Eis) := by ext <;> simp <;> ring
  change ((pairs p).card:Eis)*9=p-2+2*(-1)+2*(-1)+2*(-1)+J+star J at eq
  have q : ((((pairs p).card:ℤ)*9:ℤ):Eis) = (((p:ℤ)-8+(2*J.re-J.im):ℤ):Eis) := by
    rw [Int.cast_add,←tr]
    push_cast
    linear_combination eq
  exact_mod_cast q

theorem pair_lower (ap : p%9=4) (large : 100≤p) : p ≤ 18*(pairs p).card := by
  have dv : 3 ∣ Fintype.card (ZMod p)-1 := by rw [ZMod.card];omega
  obtain ⟨χ,h⟩ := MulChar.exists_mulChar_orderOf (ZMod p) dv primitive_root
  have eq := pair_count h
  have hn := norm_sum h
  rw [norm_formula] at hn
  have lo : (100:ℤ)≤p := by exact_mod_cast large
  by_contra! small
  have bad : 18*((pairs p).card:ℤ)<p := by exact_mod_cast small
  have n : 0≤((pairs p).card:ℤ) := by positivity
  have step : (p:ℤ)-16 < -(2*(2*(jacobiSum χ χ).re-(jacobiSum χ χ).im)) := by linarith
  have b := pow_lt_pow_left₀ step (show 0≤(p:ℤ)-16 by omega) (by decide : 2≠0)
  nlinarith [sq_nonneg ((jacobiSum χ χ).im),sq_nonneg ((p:ℤ)-100)]

#print axioms mass_formula
#print axioms pair_count
#print axioms pair_lower
end ThreeCubesResearch.ICN.Section
