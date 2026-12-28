import Mathlib
import Dec26PellSecond

/-! The signed square classes for both curves in the descent.
The content calculation extends Dec26PellClasses.square_content to arbitrary signs. -/
namespace ThreeCubesResearch.ID.Pencil

private theorem content {a b A B c k : ℤ} (hB : B ≠ 0)
    (cp : IsCoprime a b) (cp' : IsCoprime A B)
    (h : a*b*A^2=(a^2+c*a*b+k*b^2)*B^2) :
    ∃ g : ℤ, g ∣ k ∧ a*b=B^2*g := by
  obtain ⟨g,hg⟩ := cp'.symm.pow_left.pow_right.dvd_of_dvd_mul_right
    (show B^2 ∣ a*b*A^2 from ⟨_,h.trans (mul_comm _ _)⟩)
  have hD : g*A^2=a^2+c*a*b+k*b^2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hB)
    rw [hg] at h
    linear_combination h
  have hb : IsCoprime (a^2+c*a*b+k*b^2) b := by
    rw [show a^2+c*a*b+k*b^2=a^2+(c*a+k*b)*b by ring]
    exact cp.pow_left.add_mul_right_left _
  have hgb : IsCoprime g b :=
    hb.of_isCoprime_of_dvd_left ⟨A^2,hD.symm⟩
  obtain ⟨m,hm⟩ := hgb.dvd_of_dvd_mul_right (show g ∣ a*b from ⟨_,hg.trans (mul_comm _ _)⟩)
  refine ⟨g,?_,hg⟩
  apply hgb.pow_right.dvd_of_dvd_mul_right (z:=b^2)
  refine ⟨A^2-(a+c*b)*m,?_⟩
  linear_combination -hD-(a+c*b)*hm

private theorem reduce {g : ℤ} (hg : g ∣ 6^4) :
    ∃ a t : ℤ, a ∣ 6 ∧ g=a*t^2 := by
  obtain ⟨a,t,h,hs⟩ := Nat.sq_mul_squarefree g.natAbs
  have hd : a ∣ (6:ℕ) := by
    apply (hs.dvd_pow_iff_dvd (by decide : (4:ℕ)≠0)).mp
    refine dvd_trans (show a ∣ g.natAbs by rw [←h]; exact dvd_mul_left _ _) ?_
    simpa using Int.natAbs_dvd_natAbs.mpr hg
  have he : |g|=(a:ℤ)*(t:ℤ)^2 := by
    rw [←Int.natCast_natAbs,←h]
    push_cast
    ring
  have hd' : (a:ℤ) ∣ 6 := by exact_mod_cast hd
  rcases le_total 0 g with h0|h0
  · exact ⟨a,t,hd',by rwa [abs_of_nonneg h0] at he⟩
  · refine ⟨-(a:ℤ),t,neg_dvd.mpr hd',?_⟩
    rw [abs_of_nonpos h0] at he
    linear_combination -he

theorem squareClasses {x Y : ℚ} {c k : ℤ} (hk : k ∣ 6^4)
    (h : x*Y^2=x^2+(c:ℚ)*x+k) :
    ∃ a : ℤ, ∃ w : ℚ, a ∣ 6 ∧ x=a*w^2 := by
  have hg : x.num*(x.den:ℤ)*Y.num^2 =
      (x.num^2+c*x.num*x.den+k*(x.den:ℤ)^2)*(Y.den:ℤ)^2 := by
    apply Rat.intCast_inj.mp
    push_cast
    rw [←Rat.mul_den_eq_num,←Rat.mul_den_eq_num]
    linear_combination (x.den:ℚ)^2*(Y.den:ℚ)^2*h
  obtain ⟨g,hg',e⟩ := content (show (Y.den:ℤ)≠0 by exact_mod_cast Y.den_ne_zero)
    x.isCoprime_num_den Y.isCoprime_num_den hg
  obtain ⟨a,t,ha,rfl⟩ := reduce (dvd_trans hg' hk)
  have hd : (x.den:ℚ)≠0 := by exact_mod_cast x.den_ne_zero
  have he : (x.num:ℚ)*x.den=(Y.den:ℚ)^2*((a:ℚ)*t^2) := by exact_mod_cast e
  rw [←Rat.mul_den_eq_num] at he
  refine ⟨a,(Y.den:ℚ)*t/x.den,ha,?_⟩
  field_simp
  linear_combination he

theorem representatives {a : ℤ} (h : a ∣ 6) :
    a=1 ∨ a= -2 ∨ a=6 ∨ a= -3 ∨ a=2 ∨ a= -1 ∨ a=3 ∨ a= -6 := by
  have h₁ := Int.le_of_dvd (by decide : (0:ℤ)<6) h
  have h₂ := Int.le_of_dvd (by decide : (0:ℤ)<6) (neg_dvd.mpr h)
  have h₃ : -6 ≤ a := by omega
  interval_cases a <;> first | decide | contradiction

#print axioms squareClasses
#print axioms representatives
end ThreeCubesResearch.ID.Pencil
