import Dec26MATrip

/-! Discrete data for the tripling formula with integral input difference. -/
namespace ThreeCubesResearch.NormPell.Trip
namespace Return

def delta (n h A M t : ℤ) : ℤ := 3*n*h*M^2+(5*n*h^3-4*A^3)*t^2

structure Row (n h A M t S W : ℤ) : Prop where
  level : 0 < n
  pos : 0 < h
  cop : IsCoprime A h
  source : 4*(n*h^3-A^3)=M*(M^2+3*h^2*t^2)
  pair : M ≠ 0
  diff : t ≠ 0
  add : S*delta n h A M t=12*n*(n*h^3-A^3)
  sub : 3*A^3*delta n h A M t*W =
    t*(9*A^3*n*h*M^2+(11*A^3*n*h^3-8*A^6-8*n^2*h^6)*t^2)

variable {n h A M t S W : ℤ} (r : Row n h A M t S W)
include r

theorem Row.term : A^3 ∣ 8*n^2*t^3 := by
  apply (r.cop.pow_left (m:=3) |>.pow_right (n:=6)).dvd_of_dvd_mul_right
  refine ⟨t*(9*n*h*M^2+(11*n*h^3-8*A^3)*t^2)-3*delta n h A M t*W, ?_⟩
  linear_combination r.sub

theorem Row.residue : h ∣ 4*(S*t^2-3*n) := by
  apply (r.cop.symm.pow_right (n:=3)).dvd_of_dvd_mul_right
  refine ⟨n*(S*(3*M^2+5*h^2*t^2)-12*n*h^2),?_⟩
  have e := r.add
  unfold delta at e
  linear_combination -e

theorem Row.nonzero : S ≠ 0 ∧ S*t^2 ≠ 3*n := by
  have hn := r.level
  have hh := r.pos
  have e := r.add
  unfold delta at e
  constructor
  · intro hS
    rw [hS,zero_mul] at e
    have hp : 0 < M^2+3*h^2*t^2 :=
      add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero r.pair) (by positivity)
    exact (mul_ne_zero (by positivity : 12*n≠0)
      (fun hb => (mul_ne_zero r.pair hp.ne') (by rw [←r.source,hb,mul_zero]))) e.symm
  · intro bad
    have e' : 3*n^2*h*(3*M^2+h^2*t^2)=0 := by
      linear_combination t^2*e-(3*n*h*M^2+(5*n*h^3-4*A^3)*t^2)*bad
    have hm := r.pair
    exact (by positivity : 0<3*n^2*h*(3*M^2+h^2*t^2)).ne' e'

#print axioms Row.term

end Return
end ThreeCubesResearch.NormPell.Trip
