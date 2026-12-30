import Dec30NXSixGrid

/-! Stripping any cubed divisor from a primitive norm in the quadratic ring of discriminant twenty-four. -/

namespace ThreeCubesResearch.Bridge

open NX.Toric NX.Toric.Six

set_option maxHeartbeats 2500000

namespace Extract

variable {m n a b r u v : ℤ}

/-- The coefficients of the cube of u + v√6. -/
def realCube (u v : ℤ) := u^3+18*u*v^2
def imagCube (u v : ℤ) := 3*u^2*v+6*v^3

/-- A factorization a + b√6 = (u + v√6)³ (x + y√6). -/
structure Break (a b u v x y : ℤ) : Prop where
  re : a = realCube u v*x + 6*imagCube u v*y
  im : b = realCube u v*y + imagCube u v*x

theorem root (c : IsCoprime b m) (e : m ∣ N a b) :
    ∃ r : ℤ, m ∣ r^2-6 ∧ L m r a b := by
  obtain ⟨p,q,h⟩ := c
  obtain ⟨k,l⟩ := e
  unfold N at l
  exact ⟨p*a,⟨p^2*k-6*q*(p*b+1),by linear_combination p^2*l+6*(p*b+1)*h⟩,
    a*q,by linear_combination -a*h⟩

/-- In a primitive product the unused conjugate factor stays prime to the modulus. -/
theorem repeat_division (h : Minimal m r u v) (sq : m∣r^2-6)
    (c : IsCoprime b m) (mem : L m r a b)
    (e : N a b=N u v*(N u v*n)) :
    ∃ x y : ℤ, a=x*u+6*y*v ∧ b=x*v+y*u ∧
      IsCoprime y m ∧ L m r x y ∧ N x y=N u v*n := by
  obtain ⟨x,y,j,k⟩ := h.divide sq mem
  have norm : N x y=N u v*n := by
    apply mul_left_cancel₀ h.nz
    rw [← e,j,k]
    unfold N
    ring
  obtain ⟨l,i⟩ := h.mem
  have z : IsCoprime (x+r*y) m := by
    have t : v*(x+r*y)=b-y*l*m := by linear_combination -k-y*i
    have p : IsCoprime (v*(x+r*y)) m := by
      rw [t,sub_eq_add_neg,←neg_mul]
      exact c.add_mul_right_left _
    exact p.of_mul_left_right
  have f : L m r x y := by
    apply z.symm.dvd_of_dvd_mul_left
    obtain ⟨g,l⟩ := show m∣N x y by rw [norm]; exact dvd_mul_of_dvd_left (h.mem.norm sq) _
    obtain ⟨w,t⟩ := sq
    unfold N at l
    exact ⟨g-w*y^2, by linear_combination l-y^2*t⟩
  have d : IsCoprime y m := by
    obtain ⟨w,t⟩ := f
    obtain ⟨j,k,s⟩ := z
    exact ⟨2*j*r,k+j*w,by linear_combination s-j*t⟩
  exact ⟨x,y,j,k,d,f,norm⟩

theorem three_divisions (h : Minimal m r u v) (sq : m∣r^2-6)
    (c : IsCoprime b m) (mem : L m r a b)
    (e : N a b=(N u v)^3*n) :
    ∃ x y : ℤ, Break a b u v x y ∧ N x y=n := by
  obtain ⟨f,g,i,j,k,l,t⟩ := repeat_division (n:=N u v*n) h sq c mem (by linear_combination e)
  obtain ⟨X,Y,p,q,_,z,d⟩ := repeat_division h sq k l t
  obtain ⟨x,y,e₁,e₂⟩ := h.divide sq z
  refine ⟨x,y,⟨?_,?_⟩,?_⟩
  · rw [i,p,q,e₁,e₂]
    unfold realCube imagCube
    ring
  · rw [j,p,q,e₁,e₂]
    unfold realCube imagCube
    ring
  apply mul_left_cancel₀ h.nz
  rw [← d,e₁,e₂]
  unfold N
  ring

theorem strip (nz : m≠0) (c : IsCoprime b m) (e : N a b=m^3*n) :
    ∃ u v x y : ℤ, Break a b u v x y ∧
      ((N u v=m ∧ N x y=n) ∨ (N u v= -m ∧ N x y= -n)) := by
  obtain ⟨r,sq,mem⟩ := root c (show m∣N a b from ⟨m^2*n,by linear_combination e⟩)
  obtain ⟨u,v,h⟩ := exists_min nz r
  have j : |N u v|=|m| := Int.dvd_antisymm (abs_nonneg _) (abs_nonneg _)
    (by simpa using (h.det sq).1) (by simpa using h.mem.norm sq)
  rcases abs_eq_abs.mp j with a|a
  · obtain ⟨x,y,t,i⟩ := three_divisions h sq c mem (by rw [a];exact e)
    exact ⟨u,v,x,y,t,.inl ⟨a,i⟩⟩
  obtain ⟨x,y,t,i⟩ := three_divisions (n:= -n) h sq c mem (by rw [a];linear_combination e)
  exact ⟨u,v,x,y,t,.inr ⟨a,i⟩⟩

#print axioms strip

end Extract

end ThreeCubesResearch.Bridge
