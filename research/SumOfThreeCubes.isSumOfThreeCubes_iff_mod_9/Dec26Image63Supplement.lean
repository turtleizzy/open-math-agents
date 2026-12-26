import Dec26Image63Kernel
import Mathlib.RingTheory.RootsOfUnity.Lemmas

/-! A supplementary law at three. Compress a cubic Jacobi sum to a sum on
the nontrivial cubes and evaluate the product on that same set. -/
namespace ThreeCubesResearch.PrimeImage
open EisensteinResidual CubicJacobi QuadraticAlgebra Finset

variable {p : ℕ} [hp : Fact p.Prime] {χ : MulChar (ZMod p) Eis}

private theorem indicator (ho : orderOf χ=3) (a : ZMod p) :
    (1 : MulChar (ZMod p) Eis) a+χ a+χ⁻¹ a=if χ a=1 then 3 else 0 := by
  by_cases ha : a=0
  · simp [ha,MulChar.map_zero]
  have hu := isUnit_iff_ne_zero.mpr ha
  have hχ : χ^3=1 := ho ▸ pow_orderOf_eq_one χ
  have hi : χ⁻¹=χ^2 := by
    apply mul_left_cancel (a:=χ)
    rw [mul_inv_cancel, ←pow_succ',hχ]
  rw [MulChar.one_apply hu,hi,MulChar.pow_apply' _ (by decide : (2:ℕ)≠0)]
  by_cases e : χ a=1
  · rw [if_pos e,e];ring
  rw [if_neg e]
  apply mul_left_cancel₀ (sub_ne_zero.mpr e)
  linear_combination char_cube ho ha

private theorem filter_jacobi (ho : orderOf χ=3) :
    3*(∑ a : ZMod p with χ a=1, χ (1-a))=jacobiSum χ χ-2 := by
  have ne : χ ≠ 1 := fun h => by rw [h,orderOf_one] at ho;omega
  have h1 : χ (-1)=1 := (kernel_iff ho (neg_ne_zero.mpr one_ne_zero)).mpr
    ⟨-1,by ring⟩
  calc
    _ = ∑ a : ZMod p, ((1:MulChar (ZMod p) Eis) a+χ a+χ⁻¹ a)*χ (1-a) := by
      rw [sum_filter,mul_sum]
      apply sum_congr rfl
      intro a _
      rw [indicator ho]
      split <;> simp
    _ = jacobiSum 1 χ+jacobiSum χ χ+jacobiSum χ⁻¹ χ := by
      simp only [add_mul,sum_add_distrib,jacobiSum]
    _ = _ := by
      rw [jacobiSum_comm χ⁻¹ χ,jacobiSum_nontrivial_inv ne,jacobiSum_one_nontrivial ne,h1]
      ring

theorem compress {m : ℕ} (ho : orderOf χ=3) (hm : p-1=3*(m+1))
    {g : ZMod p} (hg : IsPrimitiveRoot g (p-1)) :
    jacobiSum χ χ=2+3*∑ i ∈ range m, χ (1-(g^3)^(i+1)) := by
  have np : 0<p-1 := by omega
  have : NeZero (p-1) := ⟨np.ne'⟩
  have hμ := IsPrimitiveRoot.pow np hg hm
  have he : ∑ i ∈ range (m+1), χ (1-(g^3)^i)=∑ a : ZMod p with χ a=1, χ (1-a) := by
    refine sum_bij (fun i _ => (g^3)^i) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i hi
      rw [mem_filter]
      exact ⟨mem_univ _,by rw [map_pow,map_pow,char_cube ho (hg.isUnit np.ne').ne_zero,one_pow]⟩
    · intro i hi j hj e
      exact hμ.pow_inj (mem_range.mp hi) (mem_range.mp hj) e
    · intro a ha
      have eq := (mem_filter.mp ha).2
      have an : a ≠ 0 := fun h => by simp [h,MulChar.map_zero] at eq
      obtain ⟨i,hi,ei⟩ := hg.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one an)
      rw [←ei,map_pow] at eq
      have dv := orderOf_dvd_of_pow_eq_one eq
      rw [generator_order ho hg] at dv
      obtain ⟨k,hk⟩ := dv
      exact ⟨k,mem_range.mpr (by omega),by rw [←pow_mul,←hk,ei]⟩
  have h := filter_jacobi ho
  rw [←he,sum_range_succ',pow_zero,sub_self,MulChar.map_zero,add_zero] at h
  linear_combination -h

private def im3 : Eis →+ ZMod 3 where
  toFun z := z.im
  map_zero' := by simp
  map_add' := by intros;simp

private theorem im3_mul {a b : Eis} (ha : a^3=1) (hb : b^3=1) :
    im3 (a*b)=im3 a+im3 b := by
  obtain ⟨i,hi,rfl⟩ := primitive_root.eq_pow_of_pow_eq_one ha
  obtain ⟨j,hj,rfl⟩ := primitive_root.eq_pow_of_pow_eq_one hb
  interval_cases i <;> interval_cases j <;> decide +kernel

private theorem im3_prod {s : Finset ℕ} {f : ℕ → Eis} (h : ∀ i ∈ s, f i ^ 3 = 1) :
    im3 (∏ i ∈ s, f i)=im3 (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,sum_empty]; decide +kernel
  | @insert k s hk ih =>
    have hh : ∀ i ∈ s, f i ^ 3 = 1 := fun i hi => h i (mem_insert_of_mem hi)
    have hc : (∏ i ∈ s, f i)^3=1 := by
      rw [←prod_pow]
      exact prod_eq_one hh
    rw [prod_insert hk,sum_insert hk,im3_mul (h k (mem_insert_self _ _)) hc,map_add,ih hh]

private theorem im3_zero {a : Eis} (ha : a^3=1) : im3 a=0 ↔ a=1 := by
  obtain ⟨i,hi,rfl⟩ := primitive_root.eq_pow_of_pow_eq_one ha
  interval_cases i <;> decide +kernel

private theorem both (ho : orderOf χ=3) (hs : p%3=1) :
    (jacobiSum χ χ).im ≡ 3 * (jacobiSum χ χ).re * (χ 3).im [ZMOD 9] ∧
    (9∣(jacobiSum χ χ).im ↔ χ 3=1) := by
  have np := hp.out.two_le
  obtain ⟨m,hm⟩ : ∃ m : ℕ, p-1=3*(m+1) := ⟨p/3-1,by omega⟩
  obtain ⟨g,hg⟩ := field_generator p
  let f := fun i : ℕ => 1-(g^3)^(i+1)
  have hμ := IsPrimitiveRoot.pow (by omega : 0<p-1) hg hm
  have nz : ∀ i ∈ range m, f i≠0 := by
    intro i hi
    exact sub_ne_zero.mpr (hμ.pow_ne_one_of_pos_of_lt (Nat.succ_ne_zero i)
      (Nat.succ_lt_succ (mem_range.mp hi))).symm
  have prod : (∏ i ∈ range m, f i)=m+1 := hμ.prod_one_sub_pow_eq_order
  have e : (3:ZMod p)*(m+1)=-1 := by
    have h : p=3*(m+1)+1 := by omega
    have z : (p:ZMod p)=0 := ZMod.natCast_self p
    have eq := congrArg (fun n:ℕ => (n:ZMod p)) h
    push_cast at eq
    rw [z] at eq
    linear_combination -eq
  have m0 : (m:ZMod p)+1≠0 := by
    intro h
    rw [h,mul_zero] at e
    exact (neg_ne_zero.mpr one_ne_zero) e.symm
  have h1 : χ (-1)=1 := (kernel_iff ho (neg_ne_zero.mpr one_ne_zero)).mpr ⟨-1,by ring⟩
  have hc : χ 3*χ (m+1)=1 := by rw [←map_mul,e,h1]
  have H := im3_prod (s:=range m) (f:=fun i => χ (f i)) (fun i hi => char_cube ho (nz i hi))
  rw [←map_prod,prod] at H
  let J := ∑ i ∈ range m, χ (f i)
  have eq : jacobiSum χ χ=2+3*J := compress ho hm hg
  have hi : (jacobiSum χ χ).im=3*J.im := by
    rw [eq,show (3:Eis)*J=J+J+J by ring]
    simp
    ring
  constructor
  · have h3 : (3:ZMod p) ≠ 0 := by
      intro h
      rw [h,zero_mul] at e
      exact (neg_ne_zero.mpr one_ne_zero) e.symm
    have hf := im3_mul (char_cube ho h3) (char_cube ho m0)
    rw [hc,H] at hf
    have hd : 3∣(χ 3).im+J.im := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
      rw [Int.cast_add]
      exact hf.symm.trans (by decide +kernel : im3 1=0)
    obtain ⟨k,hk⟩ := hd
    have hr : (jacobiSum χ χ).re=2+3*J.re := by
      rw [eq,show (3:Eis)*J=J+J+J by ring]
      simp
      ring
    apply Int.modEq_iff_dvd.mpr
    exact ⟨(1+J.re)*(χ 3).im-k,by rw [hi,hr]; linear_combination -3*hk⟩
  rw [hi]
  have he : 9∣3*J.im ↔ im3 J=0 := by
    change 9∣3*J.im ↔ (J.im:ZMod 3)=0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd];omega
  rw [he,←H,im3_zero (char_cube ho m0)]
  constructor
  · intro h
    rwa [h,mul_one] at hc
  · intro h
    rwa [h,one_mul] at hc

theorem supplement_explicit (ho : orderOf χ=3) (hs : p%3=1) :
    (jacobiSum χ χ).im ≡ 3 * (jacobiSum χ χ).re * (χ 3).im [ZMOD 9] :=
  (both ho hs).1

theorem supplement (ho : orderOf χ=3) (hs : p%3=1) :
    9∣(jacobiSum χ χ).im ↔ χ 3=1 := (both ho hs).2

end ThreeCubesResearch.PrimeImage
