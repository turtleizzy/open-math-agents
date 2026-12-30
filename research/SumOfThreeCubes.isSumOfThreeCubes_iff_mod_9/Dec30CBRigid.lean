import Dec30CBEnd

/-! Coefficient comparison on the conic rules out every affine pair with rational limiting sum. -/

namespace ThreeCubesResearch.Bridge

open NX.Toric

set_option maxHeartbeats 2500000

def Balance (c r t u v w : ℚ) : Prop :=
  ∀ m l : ℚ, 3*(r*(m^2+c*l^2)+t*(m*l))^2+
    (u*(m^2+c*l^2)+v*(m*l)+w*(m^2-c*l^2))^2=4*(m^2-c*l^2)^2

theorem balance {c r t u v w : ℚ} (cn : c≠0) (e : Balance c r t u v w) (wn : w≠0) :
    r=0 ∧ t=0 := by
  have wu : u=0 := by
    apply mul_left_cancel₀ (show 4*c^2*w≠0 by positivity)
    linear_combination c^2*e 1 0-e 0 1
  subst u
  have h (a : ℚ) : 12*r*t*a*(a^2+c)+4*v*w*a*(a^2-c)=0 := by
    linear_combination e a 1-e (-a) 1
  have wv : v=0 := by
    apply mul_left_cancel₀ (show 48*c*w≠0 by positivity)
    linear_combination (1+c)*h 2-2*(4+c)*h 1
  subst v
  have rt : r*t=0 := by
    linear_combination (h 2-2*h 1)/72
  have k : t^2+4*c*r^2=0 := by
    linear_combination (e 1 1+e (-1) 1-2*(1-c)^2*e 1 0)/6
  rcases mul_eq_zero.mp rt with i|i
  · rw [i] at k
    exact ⟨i,by nlinarith⟩
  have z : 4*c*r^2=0 := by simpa [i] using k
  exact ⟨by_contradiction fun j => (show 4*c*r^2≠0 by positivity) z,i⟩

theorem balance_end {s r t u v w : ℚ} (sn : s≠0) (e : Balance (s^3) r t u v w)
    {δ h j : ℝ} (hδ : δ^2=1-4*(s:ℝ)^3)
    (eh : h= -1+r-t) (ej : 3*j+δ= -u+v+w*δ)
    (f : h^3+3*h*j^2+1-δ^2=0) (g : 3*(-1-h)^2+(3*j+δ)^2=4*δ^2) : False := by
  have wn : w=0 := by
    by_contra ne
    obtain ⟨i,k⟩ := balance (pow_ne_zero _ sn) e ne
    rw [i,k] at eh
    have eq : h= -1 := by simpa using eh
    rw [eq] at f
    have δn : δ≠0 := by
      intro y
      rw [y] at hδ
      exact nonsquare_rat (y:=0) sn (by exact_mod_cast hδ)
    nlinarith [sq_pos_of_ne_zero δn,sq_nonneg j]
  rw [wn] at ej
  have α : ((-1+r-t:ℚ):ℝ)=h := by push_cast;exact eh.symm
  have β : ((-u+v:ℚ):ℝ)=3*j+δ := by push_cast;simpa using ej.symm
  let a : ℚ := -1+r-t
  let b : ℚ := -u+v
  have z : -2*a*b=0 := by
    refine (indep (a:=3*a^3+a*(b^2+(1-4*s^3))+12*s^3) sn hδ ?_).2
    unfold a b
    push_cast at α β ⊢
    rw [α,β]
    linear_combination 3*f+(3-h)*hδ
  have hn : a≠0 := by
    intro i
    have r : h=0 := by rw [← α];exact_mod_cast i
    have k : (s:ℝ)≠0 := by exact_mod_cast sn
    rw [r] at f
    have v : (s:ℝ)^3=0 := by linarith
    exact pow_ne_zero 3 k v
  have bn := (mul_eq_zero.mp z).resolve_left (mul_ne_zero (by norm_num) hn)
  apply endpt sn hδ f g
  rw [← β]
  exact_mod_cast bn

#print axioms balance
#print axioms balance_end

end ThreeCubesResearch.Bridge
