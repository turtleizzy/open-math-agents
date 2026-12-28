import Dec26GUSplitProduct
import Dec26FlexSquare

/-! A square condition from a rational quartic root on the split lattice. -/
namespace ThreeCubesResearch.Dec27GE.Quartic
open Polynomial ThreeCubesResearch.GUSplit

variable {h b v x m c d : ℤ}

def Root (h b v : ℤ) (t : ℚ) : Prop :=
  t^4+6*h*b*t^2+8*(h:ℚ)^2*v*t-3*(h:ℚ)^2*b^2=0

theorem integral {t : ℚ} (rt : Root h b v t) :
    ∃ x : ℤ, x^4+6*h*b*x^2+8*h^2*v*x-3*h^2*b^2=0 := by
  let f : ℤ[X] := X^4+C (6*h*b)*X^2+C (8*h^2*v)*X-C (3*h^2*b^2)
  have e : aeval t f = 0 := by
    simp only [f,map_add,map_sub,map_mul,map_pow,aeval_X,aeval_C]
    exact rt
  obtain ⟨x,rfl,_⟩ := exists_integer_of_is_root_of_monic
    (show f.Monic by dsimp [f]; monicity!) e
  unfold Root at rt
  norm_num at rt
  exact ⟨x,by exact_mod_cast rt⟩

theorem signed (hn : h≠0) (hc : IsCoprime h (3*b))
    (e : x^4+6*h*b*x^2+8*h^2*v*x-3*h^2*b^2=0) :
    ∃ H : ℤ, h=H^2 ∨ h= -(H^2) := by
  have div : h^2∣(x^2+3*h*b)^2 :=
    ⟨12*b^2-8*v*x,by linear_combination e⟩
  obtain ⟨y,hy⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff
    (by decide : (2:ℕ)≠0)).mp div
  let z := y-3*b
  have hz : h*z=x^2 := by unfold z; linear_combination -hy
  have hv : z^2+6*b*z+8*v*x=3*b^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    linear_combination e+(h*z+x^2+6*h*b)*hz
  have hp : IsCoprime h z := by
    apply IsRelPrime.isCoprime
    intro t ht ht'
    have dx : t∣x := (IsIntegrallyClosed.pow_dvd_pow_iff
      (by decide : (2:ℕ)≠0)).mp (by rw [sq t,←hz]; exact mul_dvd_mul ht ht')
    apply (hc.of_mul_right_left.mul_right (hc.of_mul_right_right.pow_right (n:=2))).isRelPrime ht
    rw [←hv]
    exact dvd_add (dvd_add (dvd_pow ht' (by decide)) (dvd_mul_of_dvd_right ht' _))
      (dvd_mul_of_dvd_right dx _)
  rcases lt_or_gt_of_ne hn with hl|hl
  · obtain ⟨H,hH⟩ := ThreeCubesResearch.Flex.square_of_product
      (neg_pos.mpr hl) (hp.neg_left.neg_right) (u:=x) (by simpa using hz)
    exact ⟨H,Or.inr (by omega)⟩
  obtain ⟨H,hH⟩ := ThreeCubesResearch.Flex.square_of_product hl hp hz
  exact ⟨H,Or.inl hH⟩

def CubeFree4 (m : ℤ) : Prop := ∀ p : ℤ, p^3 ∣ 4*m → IsUnit p

theorem coprime (e : 4*m=Level b c d h) (hc : CubeFree4 m) :
    IsCoprime h b := by
  apply IsRelPrime.isCoprime
  rintro p ⟨a,ha⟩ ⟨t,ht⟩
  apply hc
  rw [e,ha,ht]
  unfold Level
  exact ⟨4*t^3+9*a*t^2*c^2-d^6*a^3,by ring⟩

theorem hard (e : 4*m=Level b c d h) (hm : m%9=3) : h%3=1 := by
  have div : (9:ℤ)∣4*b^3-(d^2*h)^3-3 := by
    obtain ⟨w,hw⟩ : (9:ℤ)∣4*m-3 := by omega
    refine ⟨w-h*b^2*c^2,?_⟩
    unfold Level at e
    linear_combination hw-e
  have et := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr div
  have step : ∀ a b : ZMod 9, 4*b^3-a^3-3=0 → 3*(a-1)=0 := by decide
  have dv : (9:ℤ)∣3*(d^2*h-1) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp
    push_cast at et ⊢
    exact step _ _ et
  have e' : (3:ℤ)∣d^2*h-1 := by omega
  have e3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr e'
  have test : ∀ d h : ZMod 3, d^2*h-1=0 → h-1=0 := by decide
  have hv : (3:ℤ)∣h-1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    push_cast at e3 ⊢
    exact test _ _ e3
  omega

theorem square {t : ℚ} (rt : Root h b v t)
    (e : 4*m=Level b c d h) (hm : m%9=3) (hc : CubeFree4 m) :
    ∃ H E : ℤ, h=H^2 ∧ E^4+6*b*E^2+8*(H*v)*E-3*b^2=0 := by
  obtain ⟨x,hx⟩ := integral rt
  have h3 := hard e hm
  have hp : IsCoprime h 3 := (Int.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
  obtain ⟨H,hH|hH⟩ := signed (by omega) (hp.mul_right (coprime e hc)) hx
  · subst h
    have dv : H^2∣x^2 := by
      obtain ⟨a,ha⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff
        (by decide : (2:ℕ)≠0)).mp (show (H^2)^2∣(x^2+3*H^2*b)^2 from
          ⟨12*b^2-8*v*x,by linear_combination hx⟩)
      exact ⟨a-3*b,by linear_combination ha⟩
    obtain ⟨E,rfl⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : (2:ℕ)≠0)).mp dv
    refine ⟨H,E,rfl,?_⟩
    have hn : H≠0 := by rintro rfl; simp at h3
    apply mul_left_cancel₀ (pow_ne_zero 4 hn)
    linear_combination hx
  · have e' : (3:ℤ)∣H^2+1 := by omega
    have e3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr e'
    push_cast at e3
    exact False.elim ((show ∀ z : ZMod 3, z^2+1≠0 by decide) _ e3)

end ThreeCubesResearch.Dec27GE.Quartic
#print axioms ThreeCubesResearch.Dec27GE.Quartic.signed
#print axioms ThreeCubesResearch.Dec27GE.Quartic.square
