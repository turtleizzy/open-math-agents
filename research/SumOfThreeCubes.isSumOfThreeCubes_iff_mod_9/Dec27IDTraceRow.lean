import Dec27IDTraceBackward

/-! Integral coordinates in the split parabolic trace construction. -/
namespace ThreeCubesResearch.IDTrace
variable {n m p d a b r z : ℤ}

theorem Stage.root (s : Stage n 1 p d a b) : d∣p^2+p+1 := by
  apply (s.da.pow_right (n:=2)).dvd_of_dvd_mul_left
  refine ⟨b+d^2*(p*a+n+a),?_⟩
  linear_combination (p*a+n+a)*s.first-s.second

theorem Stage.slope (s : Stage n 1 p d a b) (hr : d*r=p^2+p+1) :
    n*p∣d*(p-1)-n*r^2 := by
  apply (cop s.rp).symm.mul_dvd
  · exact dvd_sub (dvd_mul_of_dvd_right s.rp.symm.dvd _) (dvd_mul_right _ _)
  apply (s.pd.pow_right (n:=2)).dvd_of_dvd_mul_left
  refine ⟨d^3-a-n*(p+1)*(d*r+1),?_⟩
  linear_combination s.first-n*(d*r+1)*hr

theorem Stage.ranked (s : Stage n 1 p d a b) (hr : d*r=p^2+p+1) :
    0<p ∧ d<p ∧ p<r := by
  obtain ⟨hd,hp⟩ := s.pos_left
  have hp0 := hd.trans hp
  refine ⟨hp0,hp,?_⟩
  by_contra! e
  have h := mul_le_mul_of_nonneg_left e hd.le
  nlinarith [mul_lt_mul_of_pos_right hp hp0]

theorem Stage.large (s : Stage n 1 p d a b) (hn : 3≤n)
    (hr : d*r=p^2+p+1) (hz : d*(p-1)-n*r^2=n*p*z) :
    p< -2*z := by
  obtain ⟨hp0,hp,hpr⟩ := s.ranked hr
  have h1 : d*(p-1)≤r^2 := by
    have hd := s.pos_left.1
    nlinarith [mul_le_mul hp.le (by omega : p-1≤p) (by omega : 0≤p-1) hp0.le,
      mul_self_le_mul_self hp0.le hpr.le]
  have h2 : n*r^2 > 2*(d*(p-1)) := by nlinarith [mul_le_mul_of_nonneg_right hn (sq_nonneg r)]
  have hn0 : 0<n := by omega
  apply lt_of_mul_lt_mul_left _ (show 0≤n*p by positivity)
  nlinarith [mul_lt_mul_of_pos_left (show p^2<r^2 by nlinarith) hn0]

theorem trace
    (hr : d*r=p^2+p+1) (hz : d*(p-1)-n*r^2=n*p*z) :
    n*p*r*z=p^3-1-n*r^3 := by
  linear_combination (p-1)*hr-r*hz

#print axioms trace
#print axioms Stage.slope
#print axioms Stage.large
end ThreeCubesResearch.IDTrace
