import Dec30NXTorPrimitive

/-! A single rational cube ratio recovers all three signed integer cubes on a primitive point. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric

variable {a b c d n x y z : ℤ}

theorem Primitive.recover (p : Primitive a b c) (hy : y≠0)
    (ea : a*y^3=b*x^3) (ec : c*y^3=b*z^3) :
    ∃ i j k : ℤ, a=i^3 ∧ b=j^3 ∧ c=k^3 := by
  obtain ⟨g,u,v,w,hg,hu,hv,hw,q⟩ := normalize hy x z
  rw [hu,hv,mul_pow,mul_pow] at ea
  rw [hv,hw,mul_pow,mul_pow] at ec
  have vn : v≠0 := by intro e;rw [e,mul_zero] at hv; exact hy hv
  have i : a*v^3=b*u^3 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hg)
    linear_combination ea
  have j : c*v^3=b*w^3 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hg)
    linear_combination ec
  rcases p.eq_or_neg q.cube (pow_ne_zero 3 vn) i j with h|h
  · exact ⟨u,v,w,h⟩
  refine ⟨-u,-v,-w,?_⟩
  simpa [show (-u)^3= -u^3 by ring,show (-v)^3= -v^3 by ring,
    show (-w)^3= -w^3 by ring] using h

theorem Row.nz (r : Row n a b c d) (hd : d≠0) : a≠0 ∧ b≠0 ∧ c≠0 := by
  have e := pow_ne_zero 3 hd
  rw [←r.cube] at e
  simp only [ne_eq,mul_eq_zero,not_or] at e
  exact ⟨e.1.1,e.1.2,e.2⟩

def Trivial (a b : ℤ) : Prop := ∃ u : ℚ, (a:ℚ)=(b:ℚ)*u^3

theorem Row.ratio (r : Row n a b c d) (hd : d≠0) (p : Primitive a b c)
    (h : Trivial a b) : ∃ i j k : ℤ, a=i^3 ∧ b=j^3 ∧ c=k^3 := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨an,bn,_⟩ := r.nz hd
  let u := s.num
  let v := (s.den:ℤ)
  have vn : v≠0 := by unfold v; exact_mod_cast s.den_ne_zero
  have f : a*v^3=b*u^3 := by
    rw [←s.num_div_den] at hs
    have := s.den_ne_zero
    field_simp at hs
    unfold u v
    exact_mod_cast hs
  have un : u≠0 := by
    intro z
    have e := mul_ne_zero an (pow_ne_zero 3 vn)
    rw [f,z] at e
    simp at e
  refine p.recover (x:=b*u^2) (y:=b*u*v) (z:=d*v^2) (by positivity) ?_ ?_
  · linear_combination b^3*u^3*f
  linear_combination -b^2*c*v^3*f + b*v^6*r.cube

theorem Row.solve (r : Row n a b c d) (hd : d≠0) (p : Primitive a b c)
    (h : Trivial a b) : ∃ i j k : ℤ, i^3+j^3+k^3=n := by
  obtain ⟨i,j,k,rfl,rfl,rfl⟩ := r.ratio hd p h
  exact ⟨i,j,k,r.level⟩

#print axioms Primitive.recover
#print axioms Row.ratio
#print axioms Row.solve
end Toric

end ThreeCubesResearch.NX
