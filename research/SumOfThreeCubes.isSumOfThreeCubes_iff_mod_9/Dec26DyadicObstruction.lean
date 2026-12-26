import Dec26NormAtTwo

/-! Consequences for rational pairs, half-integral examples, and a restriction
on all representations of twice an integer cube. -/
namespace ThreeCubesResearch.NormAtTwo
open DyadicNorm

theorem common_den {D : ℤ} {x y : ℚ} (eq : x^3+y^3=D) :
    x.den=y.den ∧ x.num^3+y.num^3=D*(x.den:ℤ)^3 := by
  have den : x.den=y.den := by
    apply Nat.pow_left_injective (by decide : (3:ℕ) ≠ 0)
    have he : x^3=(D:ℚ)-y^3 := eq_sub_iff_add_eq.mpr eq
    simpa only [Rat.intCast_sub_den,Rat.den_pow] using congrArg Rat.den he
  refine ⟨den,?_⟩
  apply Int.cast_injective (α:=ℚ)
  push_cast
  rw [←Rat.mul_den_eq_num,←Rat.mul_den_eq_num,←den,←eq]
  ring

theorem denominator {D a b c w : ℤ} (hd : TwoClass D) (odd : ¬2∣D)
    (hw : w≠0) (he : form a b c=D*w^3)
    {x y : ℚ} (eq : x^3+y^3=D) : 2∣x.den ∧ 2∣y.den := by
  obtain ⟨h,clr⟩ := common_den eq
  have hv : 2 ∣ x.den := by exact_mod_cast cleared hd odd hw he clr
  exact ⟨hv,h ▸ hv⟩

theorem rational_norm {D : ℤ} (hd : TwoClass D) (odd : ¬2∣D)
    {a b c : ℚ} (hn : form a b c=D)
    {x y : ℚ} (eq : x^3+y^3=D) : 2∣x.den ∧ 2∣y.den := by
  let w : ℤ := (a.den:ℤ)*b.den*c.den
  have hw : w ≠ 0 := by
    unfold w
    have ha := a.den_nz
    have hb := b.den_nz
    have hc := c.den_nz
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast ha) (by exact_mod_cast hb)) (by exact_mod_cast hc)
  have he : form (a.num*b.den*c.den) (b.num*a.den*c.den) (c.num*a.den*b.den) = D*w^3 := by
    apply Int.cast_injective (α:=ℚ)
    have lift (u v t : ℤ) : ((form u v t:ℤ):ℚ) = form (u:ℚ) (v:ℚ) (t:ℚ) := by
      simp [form]
    rw [lift]
    unfold w
    push_cast
    rw [←Rat.mul_den_eq_num,←Rat.mul_den_eq_num,←Rat.mul_den_eq_num,←hn]
    unfold form
    ring
  exact denominator hd odd hw he eq

def residual (k : ℤ) := 16+27*k^6

theorem half_pair (k : ℤ) :
    ((4+3*(k:ℚ)^3)/2)^3+((4-3*(k:ℚ)^3)/2)^3=(residual k:ℚ) := by
  simp only [residual]
  push_cast
  ring

theorem forced_halves (k : ℤ) (hk : ¬2∣k) {x y : ℚ} (eq : x^3+y^3=residual k) :
    2∣x.den ∧ 2∣y.den := by
  have ho : ¬2∣k^6 := fun h => hk (Int.prime_two.dvd_of_dvd_pow h)
  have hd : TwoClass (residual k) := by unfold residual TwoClass;omega
  have odd : ¬2∣residual k := by unfold residual;omega
  exact denominator hd odd (show (1:ℤ)≠0 by decide)
    (show form (3*k^2) 2 0 = residual k*1^3 by unfold form residual;ring) eq

theorem forced_twice_cube {x y z k : ℤ} (hk : ¬3∣k)
    (hz : 3∣z) (eq : x^3+y^3+z^3=2*k^3) : 2∣z := by
  by_contra ho
  let D := 2*k^3-z^3
  have hd : TwoClass D := by
    unfold TwoClass D
    have e := cubic z
    have f := cubic k
    omega
  have odd : ¬2∣D := by
    have hn : ¬2∣z^3 := fun h => ho (Int.prime_two.dvd_of_dvd_pow h)
    unfold D
    omega
  have hc : form (-z) k 0 = D*1^3 := by unfold form D;ring
  have hh : (2:ℤ)∣1 := cleared hd odd (by decide) hc
    (show x^3+y^3=D*1^3 by unfold D;linear_combination eq)
  exact (by decide : ¬(2:ℤ)∣1) hh

end ThreeCubesResearch.NormAtTwo
