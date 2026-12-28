import Dec27GEShiftStart

/-! Two integral divisions turn a reciprocal row into a signed plane. -/
namespace ThreeCubesResearch.GURec.State.Shift

variable {n x y l p u : ℤ}

structure Pair (n x y l p u : ℤ) : Prop where
  first : -(n^2+x^3)=y*p
  second : 2*p^3-n=x*u
  trace : 2*n^3*p=y^2-l*x
  cop : IsCoprime u p
  dvd : u*p∣u^3+2*p^3-n

theorem pair (hxy : IsCoprime x y) (hxn : IsCoprime x n)
    (hyn : IsCoprime y (2*n^3)) (hy : y≠0)
    (rel : l*x*y=2*n^3*(n^2+x^3)+y^3) :
    ∃ p u : ℤ, Pair n x y l p u := by
  have h : y∣ -(n^2+x^3) :=
    hyn.dvd_of_dvd_mul_left ⟨y^2-l*x,by linear_combination rel⟩
  obtain ⟨p,hp⟩ := h
  have tr : 2*n^3*p=y^2-l*x := by
    apply mul_left_cancel₀ hy
    linear_combination rel-2*n^3*hp
  have hu' : x∣2*p^3-n := by
    apply (show IsCoprime x (y^3) from hxy.pow_right).dvd_of_dvd_mul_left
    refine ⟨-2*x^2*((y*p)^2-y*p*n^2+n^4)-n*(l*y-2*n^3*x^2),?_⟩
    linear_combination n*rel-2*((y*p)^2-y*p*n^2+n^4)*hp
  obtain ⟨u,hu⟩ := hu'
  have hn : IsCoprime p n := by
    have h : IsCoprime (x^3) n := hxn.pow_left
    have d := (h.mul_add_left_left n).neg_left
    rw [←sq,hp] at d
    exact d.of_mul_left_right
  have hx : IsCoprime p x := by
    have h : IsCoprime (n^2) x := hxn.symm.pow_left
    have d := (h.add_mul_left_left (x^2)).neg_left
    rw [show x*x^2=x^3 by ring,hp] at d
    exact d.of_mul_left_right
  have cp : IsCoprime u p := by
    have d := hn.symm.neg_left.mul_add_left_left (2*p^2)
    rw [show p*(2*p^2)+ -n=2*p^3-n by ring,hu] at d
    exact d.of_mul_left_right
  have dp : p∣u^3-n := by
    apply (show IsCoprime p (x^3) from hx.pow_right).dvd_of_dvd_mul_left
    refine ⟨2*p^2*((x*u)^2-x*u*n+n^2)+n*y,?_⟩
    linear_combination n*hp-((x*u)^2-x*u*n+n^2)*hu
  obtain ⟨z,hz⟩ := dp
  exact ⟨p,u,hp,hu,tr,cp,cp.mul_dvd
    ⟨u^2+x,by linear_combination hu⟩ ⟨z+2*p^2,by linear_combination hz⟩⟩

variable {H : ℤ} {r : State ℤ}

theorem Ready.pair (h : Ready n H r) (hh : 0≤H) :
    ∃ p u : ℤ, Pair n r.x r.y r.l p u := by
  have f := h.row.first.of_mul_right_left
  rw [h.ea,sq] at f
  have d := h.row.last.of_mul_right_right
  rw [h.eb] at d
  have rel := h.row.valid
  unfold Valid at rel
  rw [h.ea,h.eb] at rel
  exact Shift.pair h.row.pair f.of_mul_right_left d (abs_pos.mp (hh.trans_lt h.ly))
    (by linear_combination rel)

#print axioms Ready.pair
end ThreeCubesResearch.GURec.State.Shift
