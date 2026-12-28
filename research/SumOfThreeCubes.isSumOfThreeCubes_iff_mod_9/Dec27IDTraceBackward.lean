import Dec27IDTraceStage

/-! Mutation from larger coefficients back to the original ones. -/
namespace ThreeCubesResearch.IDTrace
variable {v f h p d a b c e : ℤ}

theorem second_dvd (s : Stage (v^3*h) v a b c e) : b∣a^2+v*a+v^2 := by
  apply (s.da.pow_right (n:=2)).dvd_of_dvd_mul_left
  refine ⟨v^2*e+b^2*(a*c+v^4*h+v*c),?_⟩
  linear_combination (a*c+v^4*h+v*c)*s.first-v^2*s.second

theorem first_dvd (he : f*h=v) (s : Stage (v^3*h) v a b c e)
    (hd : d*b=a^2+v*a+v^2) : a∣d^3+v*f := by
  apply (s.pd.pow_right (n:=3)).dvd_of_dvd_mul_left
  refine ⟨v*f*c+(a+v)*((d*b)^2+d*b*v^2+v^4),?_⟩
  linear_combination -v*f*s.first+((d*b)^2+d*b*v^2+v^4)*hd-v^5*he

theorem Stage.pos_left (s : Stage v f p d a b) : 0<d ∧ d<p := by
  have hd := (s.pos.trans_le s.left).trans s.mid
  exact ⟨hd,by nlinarith [s.big]⟩

theorem backward (hv : 0<v) (hf : 0<f) (he : f*h=v) (h3 : 3∣v)
    (s : Stage (v^3*h) v a b c e) : ∃ p d, Stage v f p d a b := by
  obtain ⟨d,hd⟩ := second_dvd s
  rw [mul_comm b] at hd
  obtain ⟨p,hp⟩ := first_dvd he s hd.symm
  rw [mul_comm a] at hp
  have h9 : 9∣v^3*h := by
    obtain ⟨w,hv⟩ := h3
    exact ⟨3*w^3*h,by rw [hv];ring⟩
  have hdv : v∣v^3*h := dvd_mul_of_dvd_left (dvd_pow_self v (by decide : 3≠0)) _
  exact ⟨p,d,finish hv hf ⟨h,he.symm⟩ s.pos_left.1 s.pos_left.2.le (s.rp.of_dvd hdv)
    (s.rd.of_dvd hdv) (s.rp.of_dvd h9) (s.rd.of_dvd h9) hp.symm hd.symm⟩

theorem arbitrarily_large (k : ℕ) (hv : 0<v) (hf : 0<f) (hh : 0<h) (he : f*h=v) (h3 : 3∣v) :
    ∃ p d a b, Stage v f p d a b ∧ (k:ℤ)<p := by
  induction k generalizing v f h with
  | zero =>
    obtain ⟨p,d,s⟩ := initial hv hf ⟨h,he.symm⟩
    exact ⟨p,d,1,1,s,by simpa using s.pos_left.1.trans s.pos_left.2⟩
  | succ k ih =>
    obtain ⟨a,b,c,e,s,hl⟩ := ih (v:=v^3*h) (f:=v) (h:=v^2*h) (by positivity) hv
      (by positivity) (by ring) (dvd_mul_of_dvd_left (dvd_pow h3 (by decide : 3≠0)) _)
    obtain ⟨p,d,s'⟩ := backward hv hf he h3 s
    have hd := s'.mid
    have hp := s'.pos_left
    exact ⟨p,d,a,b,s',by omega⟩

#print axioms backward
#print axioms arbitrarily_large
end ThreeCubesResearch.IDTrace
