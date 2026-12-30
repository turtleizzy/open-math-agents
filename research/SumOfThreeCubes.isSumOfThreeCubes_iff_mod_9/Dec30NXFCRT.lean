import Dec30NXFResidue

/-! A cube modulo each power can be tested on coprime factors separately and is unaffected by a cubed unit. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric

variable {x m n s : ℤ}

theorem Local.exact_cube (s m : ℤ) : Local m (s^3) := fun _ => ⟨s,by simp⟩

theorem Local.unscale (h : Local m (s^3*x)) (c : IsCoprime s m) : Local m x := by
  intro k
  obtain ⟨u,v,p⟩ := c.pow_right (n:=k)
  obtain ⟨y,z,q⟩ := h k
  exact ⟨u*y,x*v*(1+u*s+(u*s)^2)+u^3*z,
    by linear_combination u^3*q-x*(1+u*s+(u*s)^2)*p⟩

theorem Local.crt (h : Local m x) (i : Local n x) (c : IsCoprime m n) :
    Local (m*n) x := by
  intro k
  obtain ⟨u,v,p⟩ := (c.pow_right (n:=k)).pow_left (m:=k)
  obtain ⟨y,a,e⟩ := h k
  obtain ⟨z,b,f⟩ := i k
  let t := v*n^k*y+u*m^k*z
  refine ⟨t,?_⟩
  rw [mul_pow]
  apply ((c.pow_right (n:=k)).pow_left (m:=k)).mul_dvd
  · have g : t-y=m^k*u*(z-y) := by unfold t;linear_combination y*p
    exact ⟨a-u*(t^2+t*y+y^2)*(z-y),by linear_combination e-(t^2+t*y+y^2)*g⟩
  have g : t-z=n^k*v*(y-z) := by unfold t;linear_combination z*p
  exact ⟨b-v*(t^2+t*z+z^2)*(y-z),by linear_combination f-(t^2+t*z+z^2)*g⟩

theorem away_cube (h : m ∣ x-s^3) (c : IsCoprime s m) (i : IsCoprime 3 m) :
    Local m x := by
  obtain ⟨u,v,p⟩ := c
  obtain ⟨t,q⟩ := h
  have r : IsCoprime u m := ⟨s,v,by linear_combination p⟩
  apply Local.unscale _ r
  apply away _ i
  exact ⟨u^3*t-v*(1+u*s+(u*s)^2),
    by linear_combination u^3*q+(1+u*s+(u*s)^2)*p⟩

#print axioms Local.unscale
#print axioms Local.crt
#print axioms away_cube
end Toric

end ThreeCubesResearch.NX
