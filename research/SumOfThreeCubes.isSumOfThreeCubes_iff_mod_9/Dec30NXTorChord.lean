import Dec30NXTorLine

/-! Inverse cube classes on the two inputs give three integer cubes at a primitive integral third point. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric

theorem reduce {a b K A B x y : ℤ} (ha : a≠0) (hb : b≠0)
    (hk : K≠0) (hB : B≠0) (h : Trivial a b)
    (hx : a*(K*A)=x^3) (hy : b*(K*B)=y^3) : Trivial A B := by
  obtain ⟨r,hr⟩ := h
  have r0 : r≠0 := by
    intro e
    rw [e] at hr
    simp [ha] at hr
  have y0 : y≠0 := by
    intro e
    have h0 := mul_ne_zero hb (mul_ne_zero hk hB)
    rw [hy,e] at h0
    simp at h0
  have ix : (a:ℚ)*(K*A)=x^3 := by exact_mod_cast hx
  have iy : (b:ℚ)*(K*B)=y^3 := by exact_mod_cast hy
  refine ⟨(x:ℚ)/(y*r),?_⟩
  rw [div_pow,mul_pow,←mul_div_assoc,eq_div_iff (by positivity),←ix,←iy,hr]
  ring

variable {n a b c d u v w s E J A B C D : ℤ}

theorem secant (p : Row n a b c d) (q : Row n u v w s) (pd : d≠0) (qs : s≠0)
    (e : E=edge a b c d u v w s) (j : J=edge u v w s a b c d)
    (ne : E≠J) (inv : Trivial (a*u) (b*v))
    (ea : out E J a u=(E-J)*A) (eb : out E J b v=(E-J)*B)
    (ec : out E J c w=(E-J)*C) (ed : out E J d s=(E-J)*D)
    (dn : D≠0) (prim : Primitive A B C) :
    ∃ x y z : ℤ, x^3+y^3+z^3=n := by
  have r := down p q e j ne ea eb ec ed
  obtain ⟨a0,b0,_⟩ := p.nz pd
  obtain ⟨u0,v0,_⟩ := q.nz qs
  obtain ⟨i,k,_⟩ := factors p q e j
  rw [ea] at i
  rw [eb] at k
  exact r.solve dn prim (reduce (mul_ne_zero a0 u0) (mul_ne_zero b0 v0)
    (sub_ne_zero.mpr ne) (r.nz dn).2.1 inv i k)

#print axioms reduce
#print axioms secant
end Toric

end ThreeCubesResearch.NX
