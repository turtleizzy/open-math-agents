import Dec28CompressRegular

/-! A quadratic whose two roots are cubes over any field containing them. -/
namespace ThreeCubesResearch.Sixth

variable {K : Type*} [Field K] {w t r u : K}

def trace (r u : K) := u^3-3*r*u

theorem cube_trace (he : t^2-trace r u*t+r^3=0) : ∃ v : K, v^3=t := by
  unfold trace at he
  by_cases hd : u^2-r=0
  · have sq : (t+u^3)^2=0 := by
      rw [← sub_eq_zero.mp hd] at he
      linear_combination he
    exact ⟨-u,by linear_combination -(sq_eq_zero_iff.mp sq)⟩
  refine ⟨(t+r*u)/(u^2-r),?_⟩
  rw [div_pow, div_eq_iff (pow_ne_zero _ hd)]
  linear_combination (t+u^3)*he

theorem trace_three (h : w^3=1) :
    ∃ u : K, trace (-114) u=2268*w := by
  by_cases h1 : w=1
  · exact ⟨6,by rw [h1];unfold trace;ring⟩
  have hw : w^2+w+1=0 := by
    apply (mul_eq_zero.mp (show (w-1)*(w^2+w+1)=0 by linear_combination h)).resolve_left
    exact sub_ne_zero.mpr h1
  refine ⟨12+18*w,?_⟩
  unfold trace
  linear_combination 5832*h+11664*hw

theorem trace_six (h : w^6=1) : ∃ u : K, trace (-114) u=2268*w := by
  have e : (w^3-1)*(w^3+1)=0 := by linear_combination h
  rcases mul_eq_zero.mp e with e|e
  · exact trace_three (sub_eq_zero.mp e)
  obtain ⟨u,hu⟩ := trace_three (show (-w)^3=1 by linear_combination -e)
  refine ⟨-u,?_⟩
  unfold trace at *
  linear_combination -hu

theorem cube_six (h : w^6=1) (e : t^2-2268*w*t+(-114)^3=0) :
    ∃ v : K, v^3=t := by
  obtain ⟨u,hu⟩ := trace_six h
  exact cube_trace (r:= -114) (u:=u) (by rw [hu];exact e)

#print axioms cube_six

end ThreeCubesResearch.Sixth
