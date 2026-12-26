import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-! Elementary square classes for a pair of curves related by a 2-isogeny. -/
namespace ThreeCubesResearch.PellReturn

theorem square_content {a b A B c k : ℤ} (ha : 0 < a) (hb : 0 < b) (hB : 0 < B)
    (cp : IsCoprime a b) (cp' : IsCoprime A B)
    (hk : k=3 ∨ k= -3)
    (h : a*b*A^2=(a^2+c*a*b+k*b^2)*B^2) :
    a*b=B^2 ∨ a*b=3*B^2 := by
  obtain ⟨g,hg⟩ := cp'.symm.pow_left.pow_right.dvd_of_dvd_mul_right
    (show B^2 ∣ a*b*A^2 from ⟨_,h.trans (mul_comm _ _)⟩)
  have hgp : 0 < g := by
    by_contra! he
    have hf := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg B) he
    rw [←hg] at hf
    exact (mul_pos ha hb).not_ge hf
  have hgD : g*A^2=a^2+c*a*b+k*b^2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hB.ne')
    rw [hg] at h
    linear_combination h
  have hDb : IsCoprime (a^2+c*a*b+k*b^2) b := by
    rw [show a^2+c*a*b+k*b^2=a^2+(c*a+k*b)*b by ring]
    exact cp.pow_left.add_mul_right_left _
  have hgb : IsCoprime g b :=
    hDb.of_isCoprime_of_dvd_left ⟨A^2,hgD.symm⟩
  obtain ⟨m,hm⟩ := hgb.dvd_of_dvd_mul_right (show g ∣ a*b from ⟨_,hg.trans (mul_comm _ _)⟩)
  have hgk : g ∣ k := by
    apply hgb.pow_right.dvd_of_dvd_mul_right (z:=b^2)
    refine ⟨A^2-(a+c*b)*m,?_⟩
    linear_combination -hgD-(a+c*b)*hm
  have hg3 : g ∣ 3 := by
    rcases hk with rfl|rfl
    · exact hgk
    · exact dvd_neg.mp hgk
  have hg' := Int.le_of_dvd (by decide : (0:ℤ)<3) hg3
  have hv : g = 1 ∨ g = 3 := by
    interval_cases g <;> first | decide | contradiction
  rw [hg]
  rcases hv with rfl|rfl
  · left
    ring
  · right
    ring

theorem square_classes {x Y : ℚ} {c k : ℤ} (hx : 0 < x) (hk : k=3 ∨ k= -3)
    (h : x*Y^2=x^2+(c:ℚ)*x+k) :
    ∃ w : ℚ, x=w^2 ∨ x=3*w^2 := by
  have hg : x.num*(x.den:ℤ)*Y.num^2 =
      (x.num^2+c*x.num*x.den+k*(x.den:ℤ)^2)*(Y.den:ℤ)^2 := by
    apply Rat.intCast_inj.mp
    push_cast
    rw [←Rat.mul_den_eq_num,←Rat.mul_den_eq_num]
    linear_combination (x.den:ℚ)^2*(Y.den:ℚ)^2*h
  have he := square_content (Rat.num_pos.mpr hx) (show 0<(x.den:ℤ) by exact_mod_cast x.den_pos)
    (show 0<(Y.den:ℤ) by exact_mod_cast Y.den_pos) x.isCoprime_num_den Y.isCoprime_num_den hk hg
  have hd : 0 < (x.den:ℚ) := by exact_mod_cast x.den_pos
  refine ⟨(Y.den:ℚ)/x.den,?_⟩
  rcases he with e|e
  · left
    rw [div_pow]
    apply (eq_div_iff (pow_ne_zero 2 hd.ne')).mpr
    rw [sq,←mul_assoc,Rat.mul_den_eq_num]
    exact_mod_cast e
  · right
    rw [div_pow,←mul_div_assoc]
    apply (eq_div_iff (pow_ne_zero 2 hd.ne')).mpr
    rw [sq,←mul_assoc,Rat.mul_den_eq_num]
    exact_mod_cast e

#print axioms square_classes

end ThreeCubesResearch.PellReturn
