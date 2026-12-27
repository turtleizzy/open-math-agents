import Dec26GURecProduce

/-! Separation between adjacent factors of the fixed-level
construction. -/
namespace ThreeCubesResearch.GURec.State

variable {p : State ℤ}

theorem square_gap (ha : 0<p.a) (hb : 4≤p.b) (h : p.Strong) (g : p.next.Strong)
    (hy : 1< |p.y|) : |p.y|^2 < |p.x| := by
  have ord : |p.next.y| ≤ |p.y| := g.ordered
  have cp : IsCoprime p.y p.next.y := g.pair
  have lt : |p.next.y| < |p.y| := by
    apply lt_of_le_of_ne ord
    intro e
    have dv : p.y∣p.next.y := by
      rcases abs_eq_abs.mp e with he|he <;> simp [he]
    have un := cp.isUnit_of_dvd dv
    exact hy.ne (by rcases Int.isUnit_iff.mp un with hu|hu <;> simp [hu])
  have tall : p.a*p.b+1< |p.y| :=
    (show |p.y|=1 ∨ p.a*p.b+1< |p.y| from g.tall).resolve_left hy.ne'
  have bd : |p.y|^3 ≤ |p.x| * |p.next.y|+p.a*p.b := by
    have h1 := abs_add_le (p.x*p.next.y) (-(p.a*p.b))
    have h2 : 0<p.b := by omega
    rw [abs_mul,abs_neg,abs_of_pos (mul_pos ha h2),h.valid.exchange,
      add_neg_cancel_right,abs_pow] at h1
    exact h1
  by_contra! hh
  have hp : |p.y| ≤ |p.y|^2 := by nlinarith
  have upper := mul_le_mul hh (show |p.next.y| ≤ |p.y|-1 by omega)
    (abs_nonneg _) (sq_nonneg _)
  nlinarith only [bd,upper,hp,tall]

#print axioms square_gap
end ThreeCubesResearch.GURec.State
