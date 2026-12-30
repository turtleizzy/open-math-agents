import Mathlib

/-! The quadratic equation in 1/c has a discriminant taking negative values. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Root.Runge

def a (n Q x : ℝ) := x*(x^4-14*n*x+Q)
def b (n Q x : ℝ) := 11*n*x^3-Q*x^2-n^2
def d (n Q x : ℝ) := 18*n^2*x-n*Q
def F (n Q x w : ℝ) := a n Q x+w*b n Q x+w^2*d n Q x
def G (n Q x w : ℝ) := x^4-14*n*x+Q+w*(11*n*x^2-Q*x)+18*n^2*w^2
def discr (n Q x : ℝ) := (b n Q x)^2-4*a n Q x*d n Q x

variable {n Q x w : ℝ}

theorem zero (n Q : ℝ) : F n Q 0 0=0 := by simp [F,a]

theorem small (h : F n Q x w=0) :
    x*G n Q x w=(n^2+n*Q*w)*w := by
  unfold F a b d at h
  unfold G
  linear_combination h

theorem fiber (hn : n≠0) (x Q : ℝ) :
    a n Q x≠0 ∨ b n Q x≠0 ∨ d n Q x≠0 := by
  by_contra! h
  obtain ⟨ha,hb,hd⟩ := h
  have e : Q=18*n*x := by
    apply mul_left_cancel₀ hn
    unfold d at hd
    linear_combination -hd
  rw [e] at ha hb
  unfold a at ha
  unfold b at hb
  have j : 7*x^3+n=0 := by
    apply mul_left_cancel₀ hn
    linear_combination -hb
  have k : x^2*(x^3+4*n)=0 := by linear_combination ha
  rcases mul_eq_zero.mp k with f|f
  · have := eq_zero_of_pow_eq_zero f
    rw [this] at j
    exact hn (by linarith)
  exact hn (by linarith)

private theorem real_cube (n : ℝ) : ∃ s : ℝ, s^3=n := by
  let h := |n|+1
  have p : 1≤h := by unfold h; linarith [abs_nonneg n]
  have k := le_self_pow₀ p (by decide : (3:ℕ)≠0)
  obtain ⟨s,_,hs⟩ := intermediate_value_Icc (show -h≤h by linarith)
    (show ContinuousOn (fun x : ℝ => x^3) (Set.Icc (-h) h) by fun_prop)
    (show n ∈ Set.Icc ((-h)^3) (h^3) from ⟨by unfold h at *;linarith [neg_le_abs n],
      by unfold h at *;linarith [le_abs_self n]⟩)
  exact ⟨s,hs⟩

theorem negative (hn : n≠0) (Q : ℝ) : ∃ x : ℝ, discr n Q x<0 := by
  obtain ⟨s,rfl⟩ := real_cube n
  have sn : s≠0 := by exact fun e => hn (by rw [e];ring)
  have fs : 0<316*Q^2+8892*Q*s^4+67679*s^8 := by
    nlinarith only [sq_nonneg (158*Q+2223*s^4),show 0<s^8 by positivity]
  have eq : 64*(discr (s^3) Q (-s)+discr (s^3) Q (-s/2)) =
      -(s^4)*(316*Q^2+8892*Q*s^4+67679*s^8) := by
    unfold discr a b d
    ring
  by_contra! h
  linarith only [h (-s),h (-s/2),eq,mul_pos (show 0<s^4 by positivity) fs]

#print axioms small
#print axioms fiber
#print axioms negative
end Root.Runge

end ThreeCubesResearch.NX
