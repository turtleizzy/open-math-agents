import Dec27MxJoin

/-! A fixed nonzero integral point of the auxiliary cubic has a nonzero
partial derivative. Keep its supported part while perturbing k. -/
namespace ThreeCubesResearch.GUCone.Approx.Fixed

variable {n k k' w y m d A : ℤ}

private theorem obstruction {a b c : ℤ}
    (ht : w^3-a*y^3-3*b*w*y-c=0)
    (hw : 3*w^2-3*b*y=0) (hy : -3*a*y^2-3*b*w=0) :
    (a*c-b^3)*c=0 := by
  have ew : w^2=b*y := by
    have : 3*(w^2-b*y)=0 := by linear_combination hw
    omega
  have ey : a*y^2= -(b*w) := by
    have : 3*(a*y^2+b*w)=0 := by linear_combination -hy
    omega
  have ec : c= -(b*w*y) := by linear_combination -ht+w*ew-y*ey
  have e : a*w^2*y^2+b^2*w*y=0 := by linear_combination a*y^2*ew+b*y*ey
  rw [ec]
  linear_combination b^2*e

theorem gradient (hk : k≠0) (ht : T n k w y=0) :
    W n k w y≠0 ∨ Y n k w y≠0 := by
  have hc : n^2+3*n*k+3*k^2≠0 := by
    have : 0<k^2 := sq_pos_of_ne_zero hk
    nlinarith [sq_nonneg (2*n+3*k)]
  have e : (n+3*k)*(n^2+3*n*k+3*k^2)-(n+2*k)^3=k^3 := by ring
  by_contra! bad
  exact mul_ne_zero (e.symm ▸ pow_ne_zero _ hk) hc
    (obstruction (a:=n+3*k) (b:=n+2*k) ht bad.1 bad.2)

theorem grad_part (m : ℤ) (hk : k≠0) (ht : T n k w y=0) :
    ∃ A : ℤ, A≠0 ∧ Supported m A ∧ Smooth m A n k w y := by
  rcases gradient hk ht with h|h
  · obtain ⟨A,u,e,s,hu⟩ := part m h
    exact ⟨A,left_ne_zero_of_mul (by rwa [←e]),s,Or.inl ⟨u,hu,e⟩⟩
  obtain ⟨A,u,e,s,hu⟩ := part m h
  exact ⟨A,left_ne_zero_of_mul (by rwa [←e]),s,Or.inr ⟨u,hu,e⟩⟩

theorem Smooth.change (h : Smooth m A n k w y) (e : k' ≡ k [ZMOD A*m]) :
    Smooth m A n k' w y := by
  have ha := (e.mul_left 3).add_left n
  have hb := (e.mul_left 2).add_left n
  rcases h with h|h
  · left;apply h.change
    exact (Int.ModEq.refl _).sub ((hb.mul_left 3).mul_right y)
  right
  apply h.change
  exact ((ha.mul_left (-3)).mul_right (y^2)).sub ((hb.mul_left 3).mul_right w)

theorem perturb (e : k' ≡ k [ZMOD m]) (ht : T n k w y=0) : m∣T n k' w y := by
  have ha := (e.mul_left 3).add_left n
  have hb := (e.mul_left 2).add_left n
  have hc := ((e.mul_left (3*n)).add_left (n^2)).add ((e.pow 2).mul_left 3)
  apply Int.modEq_zero_iff_dvd.mp
  refine Int.ModEq.trans (b:=T n k w y) ?_ (from_eq ht)
  exact (((Int.ModEq.refl _).sub (ha.mul_right (y^3))).sub
    (((hb.mul_left 3).mul_right w).mul_right y)).sub hc

#print axioms gradient
#print axioms perturb
end ThreeCubesResearch.GUCone.Approx.Fixed
