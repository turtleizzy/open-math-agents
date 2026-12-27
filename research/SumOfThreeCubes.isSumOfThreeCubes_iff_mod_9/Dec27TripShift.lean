import Dec27TripResultant

/-! The shift measured using the square of the difference denominator. -/
namespace ThreeCubesResearch.NormPell.Trip
namespace Return

variable {n h A M g k S W : ℤ} (r : Grid n h A M g k S W)
include r

theorem Grid.nz : S≠0 := by
  have hn := r.level
  have hh := r.pos
  have hm := r.pair
  have hk := r.den
  have hs : n*h^3-A^3≠0 := by
    intro e
    have he := r.source
    rw [e,mul_zero,zero_mul] at he
    exact (mul_ne_zero hm (by positivity : M^2*k^2+3*h^2*g^2 ≠ 0)) he
  intro bad
  have e := r.add
  rw [bad,zero_mul] at e
  exact (by positivity : 12*n*(n*h^3-A^3)*k^2≠0) e.symm

theorem Grid.k_nonzero :
    k^2 ≤ 1536 * |M| ∧ k^2 ≤ 11664*n^4 * |S| := by
  have hm := r.pair
  have hs := r.nz
  have hn := r.level
  have mk := Int.le_of_dvd (abs_pos.mpr (by positivity : 1536*M≠0))
    ((dvd_abs _ _).mpr r.kM)
  have sk := Int.le_of_dvd (abs_pos.mpr (by positivity : 11664*n^4*S≠0))
    ((dvd_abs _ _).mpr r.kS)
  rw [abs_mul,abs_of_pos (by decide : (0:ℤ)<1536)] at mk
  rw [abs_mul,abs_of_pos (by positivity : 0<11664*n^4)] at sk
  exact ⟨mk,sk⟩

theorem Grid.shift :
    disc n h A M g k*(S*g^2-3*n*k^2) =
    -3*n^2*h*k^2*(3*M^2*k^2+h^2*g^2) := by
  have e := r.add
  unfold disc at e ⊢
  linear_combination g^2*e

theorem Grid.shift_dvd : h ∣ 4*(S*g^2-3*n*k^2) := by
  apply (r.base.symm.pow_right (n:=3)).dvd_of_dvd_mul_right
  refine ⟨n*(S*(3*M^2*k^2+5*h^2*g^2)-12*n*h^2*k^2),?_⟩
  have e := r.add
  unfold disc at e
  linear_combination -e

theorem Grid.shift_large (hh : 12*n*k^2<h) : 3*n*k^2 < |S*g^2-3*n*k^2| := by
  have hn := r.level
  have hp := r.pos
  have hk := r.den
  have hm := r.pair
  have hnz : S*g^2-3*n*k^2≠0 := by
    intro b
    have e := r.shift
    rw [b,mul_zero] at e
    exact (by positivity : -3*n^2*h*k^2*(3*M^2*k^2+h^2*g^2)≠0) e.symm
  have hl := Int.le_of_dvd (abs_pos.mpr (mul_ne_zero (by decide : (4:ℤ)≠0) hnz))
    ((dvd_abs _ _).mpr r.shift_dvd)
  rw [abs_mul,abs_of_pos (by decide : (0:ℤ)<4)] at hl
  linarith only [hh,hl]

#print axioms Grid.shift_large

end Return
end ThreeCubesResearch.NormPell.Trip
