import Dec26CubicJacobi

/-! The direction of Gauss's criterion needed for the dyadic obstruction.
Pairing x and 1-x in a Jacobi sum leaves only the fixed point at 1/2. -/
namespace ThreeCubesResearch.CubicJacobi
open EisensteinResidual DyadicNorm QuadraticAlgebra Finset

private def im2 : Eis →+ ZMod 2 where
  toFun z := z.im
  map_zero' := by simp
  map_add' := by intros;simp

variable {p : ℕ} [hp : Fact p.Prime]

theorem im_two {χ : MulChar (ZMod p) Eis} (hc : χ^3=1)
    (h2 : ∃ u : ZMod p, u^3=2) : 2∣(jacobiSum χ χ).im := by
  obtain ⟨u,hu⟩ := h2
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  change im2 (∑ x, χ x * χ (1-x))=0
  rw [map_sum]
  apply Finset.sum_involution (fun x _ => 1-x)
  · intro x _
    rw [sub_sub_cancel,mul_comm (χ (1-x))]
    exact (by decide : ∀ w : ZMod 2, w+w=0) _
  · intro x _ hn he
    apply hn
    have hx : 2*x=1 := by linear_combination -he
    have un : IsUnit u := by
      apply isUnit_iff_ne_zero.mpr
      intro eq
      rw [←hu,eq] at hx
      simp at hx
    have hv : χ 2 = 1 := by
      rw [←hu,map_pow,←MulChar.pow_apply' χ (by decide : 3≠0),hc, MulChar.one_apply un]
    have heq := congrArg χ hx
    rw [map_mul,hv,one_mul,map_one] at heq
    rw [he,heq,mul_one]
    change ((1:Eis).im:ZMod 2)=0
    simp
  all_goals intros; simp

theorem principal_of_cube (p : ℕ) (prime : p.Prime) (split : p%3=1)
    (h2 : ∃ u : ZMod p, u^3=2) : Principal p := by
  let : Fact p.Prime := ⟨prime⟩
  have h : 3 ∣ Fintype.card (ZMod p)-1 := by
    rw [ZMod.card]
    omega
  obtain ⟨χ,ho⟩ := MulChar.exists_mulChar_orderOf (ZMod p) h primitive_root
  have hc : χ^3=1 := ho ▸ pow_orderOf_eq_one χ
  let J := jacobiSum χ χ
  have hn : J.norm=(p:ℤ) := norm_sum ho
  have h3 : 3∣J.im := im_three hc h
  have hd : 2∣J.im := im_two hc h2
  obtain ⟨v,hv⟩ := (show 6∣J.im by omega)
  refine ⟨J.re-3*v,v,?_⟩
  rw [← hn,norm_formula,hv]
  ring

theorem obstruction {D : ℤ} (hd : TwoClass D) (odd : ¬2∣D) {x y : ℚ}
    (eq : x^3+y^3=D) (unit : ¬2∣x.den) :
    ∃ p : ℕ, p.Prime ∧ p%3=1 ∧ (p:ℤ)∣D ∧ ∀ u : ZMod p, u^3≠2 := by
  obtain ⟨p,hp,sp,hpd,nb⟩ := missing_prime hd odd eq unit
  exact ⟨p,hp,sp,hpd,fun u hu => nb (principal_of_cube p hp sp ⟨u,hu⟩)⟩

end ThreeCubesResearch.CubicJacobi
