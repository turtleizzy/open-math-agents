import Dec27CRWeight
import Mathlib.Tactic.LinearCombination

/-! Integer lifts at prime powers, including the ramified cubic at
three and the sixth power at two and three. -/
namespace ThreeCubesResearch.CubicReturn.Line

variable {p : ℕ} [Fact p.Prime]

theorem affine_lift (p : ℕ) [Fact p.Prime] (s d : ℤ) (f : ℤ → ℤ)
    (nz : (d:ZMod p)≠0) (start : s∣f 0)
    (inc : ∀ x y : ℤ, ∃ q : ℤ, f (x+y)=f x+s*y*(d+p*q)) (k : ℕ) :
    ∃ x : ℤ, s*(p:ℤ)^k ∣ f x := by
  induction k with
  | zero => exact ⟨0,by simpa using start⟩
  | succ k ih =>
    obtain ⟨x,j,hj⟩ := ih
    let t : ℤ := (-(j:ZMod p)/d).val
    have ht : (t:ZMod p)= -(j:ZMod p)/d := by simp [t]
    obtain ⟨u,hu⟩ : (p:ℤ)∣j+t*d := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
      push_cast
      rw [ht,div_mul_cancel₀ _ nz]
      exact add_neg_cancel _
    obtain ⟨q,hq⟩ := inc x ((p:ℤ)^k*t)
    refine ⟨x+(p:ℤ)^k*t,u+t*q,?_⟩
    linear_combination hq+hj+s*(p:ℤ)^k*hu

theorem cube_regular (p : ℕ) [Fact p.Prime] (a b c : ℤ)
    (nz : ((3*a*c^2:ℤ):ZMod p)≠0) (root : (p:ℤ)∣a*c^3-b) (k : ℕ) :
    ∃ x : ℤ, (p:ℤ)^k ∣ a*x^3-b := by
  let f (x : ℤ) := a*(c+p*x)^3-b
  have step (x y : ℤ) : ∃ q : ℤ, f (x+y)=f x+p*y*(3*a*c^2+p*q) :=
    ⟨a*(3*c*(2*x+y)+p*(3*x^2+3*x*y+y^2)),by unfold f;ring⟩
  obtain ⟨x,hx⟩ := affine_lift p p _ f nz (by simpa [f] using root) step k
  exact ⟨c+p*x,dvd_trans (dvd_mul_left _ _) hx⟩

private theorem cube3nz (a c : ℤ) (u : ¬(3:ℤ)∣a*c^2) : ((a*c^2:ℤ):ZMod 3)≠0 :=
  fun e => u ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp e)

theorem cube_three (a b c : ℤ) (u : ¬(3:ℤ)∣a*c^2)
    (root : (9:ℤ)∣a*c^3-b) (k : ℕ) :
    ∃ x : ℤ, (3:ℤ)^k ∣ a*x^3-b := by
  let f (x : ℤ) := a*(c+3*x)^3-b
  have step (x y : ℤ) : ∃ q : ℤ, f (x+y)=f x+9*y*(a*c^2+3*q) :=
    ⟨a*(c*(2*x+y)+3*x^2+3*x*y+y^2),by unfold f;ring⟩
  obtain ⟨x,hx⟩ := affine_lift 3 9 _ f (cube3nz _ _ u) (by simpa [f] using root) step k
  exact ⟨c+3*x,dvd_trans (dvd_mul_left _ _) (by simpa using hx : (9:ℤ)*3^k ∣ f x)⟩

private def inc6 (x y a b c d e : ℤ) := a*(2*x+y)+b*(3*x^2+3*x*y+y^2)+
  c*(4*x^3+6*x^2*y+4*x*y^2+y^3)+d*(5*x^4+10*x^3*y+10*x^2*y^2+5*x*y^3+y^4)+
  e*(6*x^5+15*x^4*y+20*x^3*y^2+15*x^2*y^3+6*x*y^4+y^5)

theorem sixth_regular (p : ℕ) [Fact p.Prime] (b : ℤ)
    (u : ((6:ℤ):ZMod p)≠0) (root : (p:ℤ)∣1-b) (k : ℕ) :
    ∃ x : ℤ, (p:ℤ)^k ∣ x^6-b := by
  let f (x : ℤ) := (1+p*x)^6-b
  have step (x y : ℤ) : ∃ q : ℤ, f (x+y)=f x+p*y*(6+p*q) :=
    ⟨inc6 x y 15 (20*p) (15*p^2) (6*p^3) (p^4),by unfold inc6 f;ring⟩
  obtain ⟨x,hx⟩ := affine_lift p p _ f u (by simpa [f] using root) step k
  exact ⟨1+p*x,dvd_trans (dvd_mul_left _ _) hx⟩

theorem sixth_three (b : ℤ) (root : (9:ℤ)∣1-b) (k : ℕ) :
    ∃ x : ℤ, (3:ℤ)^k ∣ x^6-b := by
  let f (x : ℤ) := (1+3*x)^6-b
  have step (x y : ℤ) : ∃ q : ℤ, f (x+y)=f x+9*y*(2+3*q) :=
    ⟨inc6 x y 5 20 45 54 27,by unfold inc6 f;ring⟩
  obtain ⟨x,hx⟩ := affine_lift 3 9 2 f (by decide +kernel) (by simpa [f] using root) step k
  exact ⟨1+3*x,dvd_trans (dvd_mul_left _ _) (by simpa using hx : (9:ℤ)*3^k ∣ f x)⟩

theorem sixth_two (b : ℤ) (root : (8:ℤ)∣1-b) (k : ℕ) :
    ∃ x : ℤ, (2:ℤ)∣x-1 ∧ (2:ℤ)^k ∣ x^6-b := by
  let f (x : ℤ) := (1+4*x)^6-b
  have step (x y : ℤ) : ∃ q : ℤ, f (x+y)=f x+8*y*(3+2*q) :=
    ⟨inc6 x y 15 80 240 384 256,by unfold inc6 f;ring⟩
  obtain ⟨x,hx⟩ := affine_lift 2 8 3 f (by decide +kernel) (by simpa [f] using root) step k
  exact ⟨1+4*x,⟨2*x,by ring⟩,dvd_trans (dvd_mul_left _ _)
    (by simpa using hx : (8:ℤ)*2^k ∣ f x)⟩

#print axioms cube_regular
#print axioms cube_three
#print axioms sixth_regular
#print axioms sixth_three
#print axioms sixth_two
end ThreeCubesResearch.CubicReturn.Line
