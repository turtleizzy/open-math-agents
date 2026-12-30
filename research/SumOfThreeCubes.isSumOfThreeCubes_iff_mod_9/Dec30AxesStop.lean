import Dec30AxesPure
import Dec30AxesSpread

/-! Propagation to a square-root size vector contradicts the short gradient test. -/
namespace ThreeCubesResearch.Axes

open Stride Seven FX.Mesh RootBarrier Block Switch Ladder
variable {n D : ℤ} {p ℓ E B g b : ℕ} {A W : Vec} {T : ℕ → Vec}

variable {P X : ℕ} {L U V C x y z : ℤ}

theorem deny (pb : 0< b) (l : 0< L) (c : 0< C)
    (a : Unavailable b A W E X (C*(L+(|U| +|V|))))
    (nz : x≠0 ∨ y≠0) (m : Mark A W (X^(depth b)) x y z)
    (u : |x|≤(X:ℤ)^(side b)) (v : |y|≤(X:ℤ)^(side b))
    (r : (↑(X^(depth b):ℕ):ℤ)∣C*(L*z-(U*x+V*y))) : False := by
  have f := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (show 0≤ |U| +|V| by positivity) (a:=L)) c.le
  refine a nz m (G:=C*L) (k:=C*(U*x+V*y))
    (scale_eqs pb).2.2.2.2 (costs pb).2 (Nat.coprime_one_right E)
    (by simp) (by simp) (by positivity) ?_ ?_ ?_ ?_
  · rw [←Nat.cast_pow,show C*(U*x+V*y)-C*L*z= -(C*(L*z-(U*x+V*y))) by ring]
    exact dvd_neg.mpr r
  · exact mul_le_mul f u (abs_nonneg _) (by positivity)
  · exact mul_le_mul f v (abs_nonneg _) (by positivity)
  · rw [abs_mul,abs_of_pos c,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ c.le
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,add_mul,add_mul]
    exact le_add_of_nonneg_of_le (by positivity) (add_le_add
      (mul_le_mul_of_nonneg_left u (abs_nonneg _)) (mul_le_mul_of_nonneg_left v (abs_nonneg _)))

theorem stop (pb : 0< b) (l : 0< L) (pp : 0< P) (xp : 0< X)
    (e : Den A W (X^(depth b)) P) (c : Contact n D A W (X^(depth b)))
    (u : Unavailable b A W E X ((P:ℤ)^2*(L+(|U| +|V|))))
    (a : Exact A W (X^(depth b)) L U V) : False := by
  obtain ⟨d,z,k,t,f⟩ := a
  obtain ⟨x,y,nz,r,s,lat⟩ := square_grid _ (show 0< X^(2*m b) by positivity) A W
  rw [←half_depth] at lat
  rw [Nat.cast_pow] at r s
  obtain ⟨v,h⟩ := Switch.mark c (by positivity) lat
  have q := spread e k t (bare_tag (d:=⟨x,y,1,v⟩) lat h) f
  have bnd : (X:ℤ)^(2*m b)≤(X:ℤ)^(side b) := pow_le_pow_right₀ (by omega) (Nat.le_succ _)
  exact deny pb l (by positivity) u nz h (r.trans bnd) (s.trans bnd) q

#print axioms stop

end ThreeCubesResearch.Axes
