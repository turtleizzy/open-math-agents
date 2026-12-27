import Dec27RayForm
import Dec27PencilSigns
import FormalConjectures.Wikipedia.SumOfThreeCubes

/-! Every sufficiently large representation enters the range of the quadratic test
after permuting and possibly negating its coordinates. -/
namespace ThreeCubesResearch.RayConic
open QuarticPencil SumOfThreeCubes

def Found (n : ℤ) : Prop :=
  n≠0 ∧ ∃ s z d a b : ℤ,
    Window n s z ∧ s ∣ n-z^3 ∧ Form n s z d a b ∧ 3*n^2*d^2 ≤ s

variable {n a b c : ℤ}

theorem sign (h : a^3+b^3+c^3=n) (hb : b ≤ 0) (hc : c ≤ b)
    (ha : 0 < a+c) (hs : 8*n^2 < a+b) : a < -b-c := by
  have hn : n ≤ n^2 := by
    rcases le_or_gt n 0 with h|h
    · exact h.trans (sq_nonneg _)
    nlinarith [show 1 ≤ n by omega]
  have hp : 0 < a := by omega
  by_contra! he
  by_cases hz : c=0
  · have hr : a^3=n := by simpa [hz,show b=0 by omega] using h
    have h1 : a ≤ a^3 := by
      simpa using pow_le_pow_right₀ (show 1 ≤ a by omega) (by decide : 1 ≤ 3)
    omega
  have hu : 0 < -c*(a+c) := mul_pos (show 0 < -c by omega) ha
  have hm := mul_le_mul_of_nonneg_left (show 1 ≤ -c*(a+c) by omega) hp.le
  have hi := pow_le_pow_left₀ (show 0 ≤ -b by omega) (show -b ≤ a+c by omega) 3
  linarith only [h,hi,hm,hs,hb,hp,hn,sq_nonneg n]

theorem far (hn : n ≠ 0) (h : Far n) : Found (-n) := by
  obtain ⟨a,b,c,he,hb,hc,ha,hs⟩ := h
  have hlt := sign he hb hc ha hs
  have hu : 8*n^2 < -b-c := by omega
  have h1 : 1 ≤ -b-c := by linarith only [hu,sq_nonneg n]
  have h2 : -n < -b-c := by
    have : 1 ≤ |n| := Int.one_le_abs hn
    nlinarith [sq_abs n,neg_le_abs n]
  have h3 : -b-c ≤ (-b-c)^2 := by nlinarith
  have h4 : -b-c ≤ (-b-c)^3 := by
    simpa using pow_le_pow_right₀ h1 (by decide : 1 ≤ 3)
  have hx : (-b)^3+(-b-c- -b)^3+(-a)^3= -n := by linear_combination -he
  refine ⟨neg_ne_zero.mpr hn,-b-c,-a,1,-b,2*(-b)-(-b-c),
    ⟨by omega,by omega,by omega,h2.trans_le h4⟩,?_,?_,?_⟩
  · refine ⟨b^2-b*c+c^2,?_⟩
    linear_combination he
  · simpa only [one_mul] using of_row hx (by decide : (0:ℤ)<1)
  · rw [neg_sq,one_pow,mul_one]
    linarith only [hu,sq_nonneg n]

theorem Found.sound (h : Found n) : IsSumOfThreeCubes n := by
  obtain ⟨hn,s,z,d,a,b,w,v,q,hs⟩ := h
  obtain ⟨x,hx⟩ := q.row w hn v hs
  exact ⟨x,s-x,z,hx.symm⟩

#print axioms far
#print axioms Found.sound
end ThreeCubesResearch.RayConic
