import Dec27GEFlex
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.EuclideanDomain.Int

/-! A three-adic restriction on the scaled rational planes. -/
namespace ThreeCubesResearch.GEFlex

variable {a b f g x y z : ℤ}

private theorem norm9 (h : ¬ (3∣a ∧ 3∣b)) : ¬9∣N a b := by
  have unit : ¬ ((3:ZMod 9)*a=0 ∧ (3:ZMod 9)*b=0) := by
    rintro ⟨e,k⟩
    have d := (ZMod.intCast_zmod_eq_zero_iff_dvd (3*a) 9).mp (by push_cast; exact e)
    have c := (ZMod.intCast_zmod_eq_zero_iff_dvd (3*b) 9).mp (by push_cast; exact k)
    omega
  have test : ∀ a b : ZMod 9, ¬ (3*a=0 ∧ 3*b=0) → a^2-a*b+b^2≠0 := by decide
  intro dv
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr dv
  unfold N at e
  push_cast at e
  exact test _ _ unit e

private theorem norm27 (h : ¬ (3∣a ∧ 3∣b)) : ¬27∣N a b^2 := by
  intro d
  have d3 := Int.prime_three.dvd_of_dvd_pow (n:=2) (show 3∣N a b^2 by omega)
  obtain ⟨t,ht⟩ := d3
  rw [ht,mul_pow] at d
  have e := Int.prime_three.dvd_of_dvd_pow (n:=2) (show 3∣t^2 by norm_num at d; omega)
  exact norm9 h (by omega)

private theorem den (h : ¬ (3∣a ∧ 3∣b)) (hg : ¬3∣g)
    (hyz : ¬3∣y+z) (hf : 3∣f)
    (row : A a b f g*x+B a b f g*y+C a b f g*z=0) : False := by
  have cp := Int.prime_three.coprime_iff_not_dvd.mpr hg
  have cz := Int.prime_three.coprime_iff_not_dvd.mpr hyz
  obtain ⟨u,rfl⟩ := hf
  have e : 27∣g^3*N a b^2*(y+z) := by
    unfold A B C at row
    exact ⟨-g*N a b*u^2*x-(2*a-b)*u^3*y-(2*b-a)*u^3*z,by linear_combination row⟩
  apply norm27 h
  apply (show IsCoprime 27 (g^3) from (cp.pow_left (m:=3)).pow_right).dvd_of_dvd_mul_left
  exact (show IsCoprime 27 (y+z) from cz.pow_left (m:=3)).dvd_of_dvd_mul_right e

private theorem unit_sum {q : ℤ} (h : ¬ (3∣a ∧ 3∣b)) (hf : ¬3∣f)
    (sq : q^2=Base a b f g) : ¬3∣a+b := by
  intro hs
  obtain ⟨u,hu⟩ := hs
  have hn : 3∣N a b := ⟨3*u^2-a*b,by
    unfold N
    linear_combination (a+b+3*u)*hu⟩
  obtain ⟨v,hv⟩ := hn
  have hq : 3∣q^2 := by
    unfold Base at sq
    rw [hu,hv] at sq
    exact ⟨3*(3*g^3*v^2+u*f^3)^2-4*v*f^6,by linear_combination sq⟩
  obtain ⟨w,hw⟩ := Int.prime_three.dvd_of_dvd_pow hq
  have e : 9∣N a b*(4*f^6) := by
    unfold Base at sq
    rw [hu,hv,hw] at sq
    rw [hv]
    exact ⟨(3*g^3*v^2+u*f^3)^2-w^2,by linear_combination sq⟩
  have cf := Int.prime_three.coprime_iff_not_dvd.mpr hf
  apply norm9 h
  apply (show IsCoprime 9 (4*f^6) from
    ((Int.prime_three.coprime_iff_not_dvd.mpr (by decide : ¬(3:ℤ)∣4)).mul_right
      cf.pow_right).pow_left (m:=2)).dvd_of_dvd_mul_right e

set_option maxHeartbeats 3000000 in
private theorem unit_table (hs : ¬3∣a+b) (hf : ¬3∣f) :
    ¬9∣A a b f g+B a b f g+C a b f g := by
  have test : ∀ a b f g : ZMod 9, 3*(a+b)≠0 → 3*f≠0 →
      let h := a^2-a*b+b^2
      3*g*h*f^2+(g^3*h^2+(2*a-b)*f^3)+(g^3*h^2+(2*b-a)*f^3)≠0 := by
    decide +kernel
  have v : (3:ZMod 9)*(a+b)≠0 := by
    intro he
    have d := (ZMod.intCast_zmod_eq_zero_iff_dvd (3*(a+b)) 9).mp (by push_cast; exact he)
    omega
  have w : (3:ZMod 9)*f≠0 := by
    intro he
    have d := (ZMod.intCast_zmod_eq_zero_iff_dvd (3*f) 9).mp (by push_cast; exact he)
    omega
  intro dv
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr dv
  unfold A B C N at e
  push_cast at e
  exact test a b f g v w e

theorem no_base {q : ℤ} (h : ¬ (3∣a ∧ 3∣b)) (hfg : ¬ (3∣f ∧ 3∣g))
    (hy : ¬3∣y) (hx : 3∣x-y) (hz : 3∣z-y)
    (row : A a b f g*x+B a b f g*y+C a b f g*z=0)
    (sq : q^2=Base a b f g) : False := by
  have hyz : ¬3∣y+z := by omega
  have hf : ¬3∣f := by
    intro e
    exact den h (by omega) hyz e row
  have hs := unit_sum h hf sq
  have dC : 3∣C a b f g := by
    apply (Int.prime_three.coprime_iff_not_dvd.mpr hyz).dvd_of_dvd_mul_right
    unfold A B C at row
    unfold C
    exact ⟨-g*N a b*f^2*x-(a-b)*f^3*y,by linear_combination row⟩
  obtain ⟨d,hd⟩ := dC
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hz
  apply unit_table (g:=g) hs hf
  have cy := Int.prime_three.coprime_iff_not_dvd.mpr hy
  apply (show IsCoprime 9 y from cy.pow_left (m:=2)).dvd_of_dvd_mul_right
  refine ⟨-g*N a b*f^2*u-d*v,?_⟩
  unfold A at row ⊢
  linear_combination row - (3*g*N a b*f^2)*hu - C a b f g*hv - 3*v*hd

#print axioms no_base

end ThreeCubesResearch.GEFlex
