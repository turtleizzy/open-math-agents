import Dec30NXSpacing

/-! A uniform obstruction to retaining the level under a nonzero move with a fixed primitive flag and multiplier. -/

namespace ThreeCubesResearch.NX
open NormGrid EisensteinResidual

set_option maxHeartbeats 2000000

theorem distinct_e {v : Vec Eis} {X Y : Row} {p : Eis} (h : zeroLine v)
    (hk : kappa v≠0) (hx : Link v X p) (hy : Link v Y p) (hne : X≠Y) :
    X.e-Y.e≠0 := by
  intro e
  have q := separate h hk hx hy
  rw [e] at q
  exact hne (same_unique (norm_pos (last_k hk)).ne' q)

theorem twin_identity {v : Vec Eis} {X Y : Row} {p : Eis} (h : zeroLine v)
    (hk : kappa v≠0) (hx : Link v X p) (hy : Link v Y p) (hne : X≠Y)
    (e : value X=value Y) :
    4*p.norm*big v*(v.t.norm)^2 =
      3*(2*v.t.norm*center v X+(X.e-Y.e)*(kappa v)^2)^2+
      (X.e-Y.e)^2*(kappa v)^4 :=
  twin h (middle_k hk) hx (distinct_e h hk hx hy hne)
    (same_value (separate h hk hx hy) e)

theorem twin_bound {v : Vec Eis} {X Y : Row} {p : Eis} (h : zeroLine v)
    (hk : kappa v≠0) (hp : Primitive v) (hx : Link v X p) (hy : Link v Y p)
    (hne : X≠Y) (e : value X=value Y) :
    (kappa v)^4 ≤ 4*p.norm^2*big v := by
  have t := twin_identity h hk hx hy hne e
  have ne := distinct_e h hk hx hy hne
  have q : (X.e-Y.e)^2*(kappa v)^4 ≤ 4*p.norm*big v*(v.t.norm)^2 := by
    rw [t]
    exact le_add_of_nonneg_left (by positivity)
  have pos : 0 < 4*p.norm*big v :=
    pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) q) (sq_nonneg _)
  have pn : 0 < p.norm := by
    have p0 : p.norm ≠ 0 := by
      intro e
      simp [e] at pos
    exact lt_of_le_of_ne (norm_nonneg p) p0.symm
  have d := Int.le_of_dvd (by positivity) (spacing h hk hp hx hy).2
  apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero ne)
  refine q.trans ?_
  calc
    _ ≤ 4*p.norm*big v*((X.e-Y.e)^2*p.norm) := mul_le_mul_of_nonneg_left d pos.le
    _ = _ := by ring

theorem rigid {v : Vec Eis} {X Y : Row} {p : Eis} (h : zeroLine v)
    (hk : kappa v≠0) (hp : Primitive v) (hx : Link v X p) (hy : Link v Y p)
    (e : value X=value Y) (bound : 4*p.norm^2*big v < (kappa v)^4) : X=Y := by
  by_contra ne
  exact not_le.mpr bound (twin_bound h hk hp hx hy ne e)

theorem small_error {v : Vec Eis} {X Y : Row} {p : Eis} (h : zeroLine v)
    (hk : kappa v≠0) (hp : Primitive v) (hx : Link v X p) (hy : Link v Y p)
    (hg : gamma v≠0) (hn : p≠0)
    (q : (X.defect-Y.defect)^2*p.norm < (gamma v)^2) : X=Y := by
  have d := gap h hk hp hx hy
  have dv : (gamma v)^2 ∣ (X.defect-Y.defect)^2*p.norm := by
    obtain ⟨r,hr⟩ := d
    refine ⟨r.norm,?_⟩
    apply Int.cast_injective (α:=Eis)
    have e := congrArg star hr
    simp only [star_mul,star_intCast] at e
    simp only [Int.cast_mul,Int.cast_pow,norm_eis]
    linear_combination ((X.defect-Y.defect:ℤ):Eis)*star p*hr+(gamma v:Eis)*r*e
  have u : X.defect-Y.defect=0 := by
    by_contra ne
    have pn := norm_pos hn
    exact not_le.mpr q (Int.le_of_dvd (by positivity) dv)
  have t := congrArg Row.defect (separate h hk hx hy)
  rw [delta_merge,delta_merge,delta_step,sub_eq_zero.mp u] at t
  have f : X.e-Y.e=0 := by
    apply mul_left_cancel₀ hg
    linear_combination -t
  by_contra ne
  exact (distinct_e h hk hx hy ne) f

#print axioms twin_identity
#print axioms twin_bound
#print axioms rigid
#print axioms small_error

end ThreeCubesResearch.NX
