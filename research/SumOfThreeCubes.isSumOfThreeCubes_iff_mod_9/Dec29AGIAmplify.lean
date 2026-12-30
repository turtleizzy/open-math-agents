import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-! Coordinate identities for moving even prime powers. -/
namespace ThreeCubesResearch.AGI.Amplify

set_option maxHeartbeats 1800000

theorem model (m H c r x y z : ℚ)
    (hm : c^3*H=r^6-4*m) (hs : x+y=r^2) (hc : c ≠ 0) :
    let X := -12*z/c^2
    let Y := 36*r*(x-y)/c^3
    x^3+y^3+z^3=m ↔ c^3*(X^3-Y^2)=432*H := by
  dsimp
  have hr :
      c^3*(c^3*((-12*z/c^2)^3-(36*r*(x-y)/c^3)^2)-432*H) =
      -1728*(x^3+y^3+z^3-m) := by
    obtain rfl := show y = r^2-x by linarith only [hs]
    field_simp
    linear_combination -432 * hm
  constructor
  · intro h
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp _).resolve_left (pow_ne_zero 3 hc)
    rw [hr]
    simp [h]
  · intro h
    rw [h, sub_self, mul_zero] at hr
    linarith only [hr]

theorem exact (m H c r x y z a b q : ℤ)
    (hm : c^3*H=r^6-4*m)
    (he : c^3*(4*a^3-(2*b+q^3)^2)=27*H*q^6)
    (hs : x+y=r^2*q^3)
    (hd : 9*r*(x-y)=c^3*(2*b+q^3))
    (hz : 3*z=-(c^2)*a) :
    x^3+y^3+(z*q)^3=m*(q^3)^3 := by
  have hx : 108*(x^3+y^3+(z*q)^3-m*(q^3)^3) =
      27*(x+y)^3 + q^3*((9*r*(x-y))^2+4*(3*z)^3) -
        108*m*q^9 := by
    linear_combination 81*(x-y)^2*hs
  rw [hs,hd,hz] at hx
  have h0 : 108*(x^3+y^3+(z*q)^3-m*(q^3)^3)=0 := by
    rw [hx]
    linear_combination -27*q^9*hm - c^3*q^3*he
  linarith only [h0]

theorem reduced (r x y c b q : ℤ) (hc : IsCoprime c q)
    (hb : IsCoprime b q)
    (hs : x+y=r^2*q^3)
    (hd : 9*r*(x-y)=c^3*(2*b+q^3))
    (ho : IsCoprime 2 q) :
    IsCoprime (x-y) (q^3) ∧ IsCoprime x (q^3) := by
  have hcop : IsCoprime (9*r*(x-y)) (q^3) := by
    rw [hd]
    exact hc.pow_left.pow_right.mul_left
      (by simpa using ((ho.mul_left hb).pow_right (n:=3)).add_mul_left_left 1)
  have hdif := hcop.of_mul_left_right
  refine ⟨hdif, ?_⟩
  have hsum : IsCoprime (2*x) (q^3) := by
    rw [show 2*x = (x-y)+q^3*r^2 by linarith only [hs]]
    exact hdif.add_mul_left_left _
  exact hsum.of_mul_left_right

theorem even_reduced (r x y c b q : ℤ)
    (hc : IsCoprime c q) (hb : IsCoprime b q)
    (hs : x+y=r^2*q^3)
    (hd : 9*r*(x-y)=c^3*(2*b+q^3))
    (hpar : ∃ a : ℤ, 2*a=9*r^3+c^3) :
    IsCoprime x (q^3) := by
  obtain ⟨a,ha⟩ := hpar
  have hx : 9*r*x = c^3*b + q^3*a := by
    have : 2*(9*r*x-(c^3*b+q^3*a))=0 := by
      linear_combination hd + 9*r*hs - q^3*ha
    linarith only [this]
  have hcop : IsCoprime (9*r*x) (q^3) := by
    rw [hx]
    exact (hc.pow_left.mul_left hb).pow_right.add_mul_left_left a
  exact hcop.of_mul_left_right

theorem no_four {K : Type*} [Field K] {ω e u v : K}
    (hω : ω^2 + ω + 1 = 0) (h1 : ω ≠ 1) (he : e ≠ 0)
    (hu : u^2 = e - ω*e) (hv : v^2 = e - ω^2*e) :
    ∃ t : K, t^2 = -1 := by
  have h3 : ω^3 = 1 := by linear_combination (ω-1)*hω
  have huv : u^2 = -ω*v^2 := by
    rw [hu,hv]
    linear_combination -e*h3
  have hn : v ≠ 0 := by
    intro h
    have : (1-ω)*e=0 := by rw [show (1-ω)*e=u^2 by rw [hu]; ring, huv, h]; ring
    exact h1 (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right he)).symm
  refine ⟨ω*u/v, ?_⟩
  rw [div_pow, mul_pow, huv, div_eq_iff (pow_ne_zero 2 hn)]
  linear_combination -v^2*h3

theorem multiples {G : Type*} [AddMonoid G] {P : G}
    {d : ℕ} (hd : 0 < d) (ho : addOrderOf P = 2*d) (j : ℕ) :
    j • P ≠ 0 ∧ 2 • (j • P) = 0 ↔ ∃ t : ℕ, Odd t ∧ j=d*t := by
  rw [← mul_smul, Ne, ← addOrderOf_dvd_iff_nsmul_eq_zero,
    ← addOrderOf_dvd_iff_nsmul_eq_zero, ho, Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]
  constructor
  · rintro ⟨he, t, rfl⟩
    refine ⟨t, Nat.not_even_iff_odd.mp ?_, rfl⟩
    intro h
    exact he (by rw [mul_comm 2]; exact Nat.mul_dvd_mul_iff_left hd |>.mpr (even_iff_two_dvd.mp h))
  · rintro ⟨t,ht,rfl⟩
    refine ⟨?_,dvd_mul_right _ _⟩
    intro h
    rw [mul_comm 2] at h
    exact Nat.not_even_iff_odd.mpr ht (even_iff_two_dvd.mpr ((Nat.mul_dvd_mul_iff_left hd).mp h))

theorem torsion_compare {K : Type*} [Field K] (a b c d : K)
    (hs : a+b+c=0) :
    -d*a^2 - (-d*b^2) = (a-b)*d*c := by
  linear_combination -d*(a-b)*hs

theorem density (N M I : ℕ) (hn : N=2 ∨ 8 ≤ N)
    (hm : 2*M ≤ N) (hi : N=2 → M=1 → I=1) :
    3*M+4 ≤ 2*N + 3*I := by
  rcases hn with hn | hn
  · by_cases h : M=1
    · have := hi hn h
      omega
    · omega
  · omega

#print axioms model
#print axioms exact
#print axioms reduced
#print axioms even_reduced
#print axioms no_four
#print axioms multiples
#print axioms torsion_compare
#print axioms density
end ThreeCubesResearch.AGI.Amplify
