import Dec27IDTraceLower

/-! Bounding the height of an integral output by its total. -/
namespace ThreeCubesResearch.IDTraceNorm

variable {x y z n S : ℤ}

theorem least (a b c : ℤ) :
    |a|^3 ≤ |a*b*c| ∨ |b|^3 ≤ |a*b*c| ∨ |c|^3 ≤ |a*b*c| := by
  have l : ∀ u v w : ℤ, |u| ≤ |v| → |u| ≤ |w| → |u|^3 ≤ |u*v*w| := by
    intro u v w hu hv
    rw [pow_succ, pow_two, abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hu (abs_nonneg _)) hv
      (abs_nonneg _) (by positivity)
  rcases le_total |a| |b| with h|h
  · rcases le_total |a| |c| with g|g
    · exact Or.inl (l _ _ _ h g)
    · right; right
      rw [show a*b*c=c*a*b by ring]
      exact l _ _ _ g (g.trans h)
  · rcases le_total |b| |c| with g|g
    · right; left
      rw [mul_comm a b]
      exact l _ _ _ h g
    · right; right
      rw [show a*b*c=c*b*a by ring]
      exact l _ _ _ g (g.trans h)

theorem first_upper (s : x+y+z=S) (f : F x y z=n) (hc : ∀ a : ℤ, a^3≠n)
    (l : |S-x|^3 ≤ |(S-x)*(S-y)*(S-z)|) :
    Q x y z ≤ 24*|S|^3+9*|n| := by
  have hn := abs_nonneg n
  have he : 3*((S-x)*(S-y)*(S-z)) = S^3-n := by
    rw [←s,←f]
    unfold F
    ring
  have h₁ : 3*|S-x|^3 ≤ |S|^3+|n| := by
    have t := abs_add_le (S^3) (-n)
    rw [←sub_eq_add_neg,←he,abs_mul,abs_of_pos (by decide : (0:ℤ)<3),abs_pow,abs_neg] at t
    linarith
  have h₂ : 3*|x|^3 ≤ 16*|S|^3+4*|n| := by
    have t := abs_add_le S (-(S-x))
    rw [show S + -(S-x)=x by ring,abs_neg] at t
    have j := pow_le_pow_left₀ (abs_nonneg x) t 3
    have k := cube_add (abs_nonneg S) (abs_nonneg (S-x))
    linear_combination 3*j+3*k+4*h₁
  have p : (S-x)*(y^2-y*z+z^2)=n-x^3 := by
    rw [←s,←f]
    unfold F
    ring
  have hp : 1≤|S-x| := by
    have hx : S-x ≠ 0 := by intro hx; rw [hx,zero_mul] at p; exact hc x (by omega)
    have := abs_pos.mpr hx
    omega
  have q : 0≤y^2-y*z+z^2 := by nlinarith [sq_nonneg (y-z),sq_nonneg y,sq_nonneg z]
  have j := abs_add_le n (-(x^3))
  rw [←sub_eq_add_neg,←p,abs_mul,abs_of_nonneg q,abs_neg,abs_pow] at j
  have h₃ : y^2+z^2 ≤ 2*(|n|+|x|^3) := by
    have a := le_mul_of_one_le_left q hp
    nlinarith [sq_nonneg (y-z)]
  have h₄ : x^2 ≤ |x|^3 := by
    rcases eq_or_ne x 0 with g|g
    · simp [g]
    · have u : 1 ≤ |x| := by have := abs_pos.mpr g;omega
      rw [pow_succ |x| 2,sq_abs]
      exact le_mul_of_one_le_right (sq_nonneg _) u
  have h₅ : 2*Q x y z ≤ 3*(x^2+y^2+z^2) := by
    unfold Q
    nlinarith [sq_nonneg (x+y+z)]
  linarith

theorem upper (s : x+y+z=S) (f : F x y z=n) (hc : ∀ a : ℤ, a^3≠n) :
    Q x y z ≤ 24*|S|^3+9*|n| := by
  rcases least (S-x) (S-y) (S-z) with l|l|l
  · exact first_upper s f hc l
  · rw [show Q x y z=Q y x z by unfold Q; ring]
    rw [mul_comm (S-x)] at l
    exact first_upper (by omega) (by unfold F at *; linarith) hc l
  · rw [show Q x y z=Q z x y by unfold Q; ring]
    rw [show (S-x)*(S-y)*(S-z)=(S-z)*(S-x)*(S-y) by ring] at l
    exact first_upper (by omega) (by unfold F at *; linarith) hc l

#print axioms upper
end ThreeCubesResearch.IDTraceNorm
