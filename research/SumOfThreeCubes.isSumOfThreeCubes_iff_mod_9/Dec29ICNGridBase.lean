import Mathlib

/-! Cubic and conjugation identities used for the three compatible lifts. -/

namespace ThreeCubesResearch.ICN.FullGrid
variable {F : Type*} [Field F]

structure World (F : Type*) [Field F] where
  w : F
  cyc : w^2+w+1=0
  r : F ≃+* F
  c : F ≃+* F
  rw' : r w = w
  cw : c w = w^2
  rrr : ∀ t, r (r (r t)) = t
  cc : ∀ t, c (c t) = t
  cr : ∀ t, c (r t) = r (r (c t))

namespace World
variable (K : World F)
def adj (a : F) := K.r a * K.r (K.r a)
def N (a : F) := a * K.adj a

theorem w3 : K.w^3 = 1 := by
  linear_combination (K.w-1) * K.cyc
theorem w4 : K.w^4 = K.w := by rw [pow_succ,K.w3,one_mul]
theorem w_ne : K.w ≠ 0 := by
  intro h
  have e := K.cyc
  simp [h] at e

theorem Nmul (a b : F) : K.N (a*b) = K.N a * K.N b := by
  simp only [N,adj,map_mul]
  ring
theorem Nr (a : F) : K.N (K.r a) = K.N a := by
  unfold N adj
  rw [K.rrr]
  ring
theorem crr (a : F) : K.c (K.r (K.r a)) = K.r (K.c a) := by
  rw [K.cr,K.cr,K.rrr]
theorem cadj (a : F) : K.c (K.adj a) = K.adj (K.c a) := by
  simp only [adj,map_mul,cr]
  rw [K.rrr]
  ring
theorem Nne {a : F} (h : a ≠ 0) : K.N a ≠ 0 := by
  simp only [N,adj,ne_eq,mul_eq_zero,map_eq_zero]
  tauto

theorem marked_norm (t a b z : F) (st : K.r t = K.w*t)
    (sa : K.r a = a) (sb : K.r b = b) (sz : K.r z = z)
    (ht : t^3 = a^3+b^3+z^3) (v : F) (sv : K.r v = v) (v3 : v^3 = 1) :
    K.N (z+v*(a+b-t)) = (z+v*(a+b))^3-(a^3+b^3+z^3) := by
  unfold N adj
  simp only [map_add,map_mul,map_sub,sz,sv,sa,sb,st,K.rw']
  linear_combination
    -v*t*(z+v*(a+b))^2*K.cyc +
    v^2*t^2*(z+v*(a+b))*K.w*K.cyc -
    v^3*t^3*K.w3 - t^3*v3 - ht

theorem marked_pair (t a b z : F) (ht : t^3 = a^3+b^3+z^3) :
    (z+K.w*(a+b-t)) * (z+K.w^2*(a+b-t)) * (a+b+z-t)
      = 3*(a+b)*(t-a)*(t-b) := by
  linear_combination z*(a+b-t)*(a+b+z-t)*K.cyc +
    (a+b-t)^2*(a+b+z-t)*K.w3 - ht

theorem marked_coord (a b z : F) :
    (z+K.w^2*(a+b))^3-(a^3+b^3+z^3)
        = 3*(a+b)*(a+K.w*z)*(b+K.w*z) := by
  linear_combination (3*z*(a+b)^2*K.w+(a+b)^3*(K.w^3+1))*K.w3

theorem marked_phase (a b z : F) :
    (z+K.w*(a+b))^3-(a^3+b^3+z^3)
        = 3*K.w^2*(a+b)*(a+K.w^2*z)*(z+K.w*b) := by
  linear_combination
    ((a+b)^3-3*(a+b)*(a*b+K.w*z^2+K.w^2*b*z))*K.w3

#print axioms Nmul
#print axioms cadj
#print axioms marked_norm
#print axioms marked_pair
#print axioms marked_coord
#print axioms marked_phase
end World

structure Row (K : World F) where
  x : F
  y : F
  z : F
  t : F
  A : F
  B : F
  C : F
  U : F
  rx : K.r x = x
  ry : K.r y = y
  rz : K.r z = z
  cx : K.c x = x
  cy : K.c y = y
  cz : K.c z = z
  rt : K.r t = K.w*t
  ct : K.c t = t
  cA : K.c A = A
  cB : K.c B = B
  cC : K.c C = C
  ht : t^3 = x^3+y^3+z^3
  abc : A*B*C = x+y+z-t
  na : K.N A = y+z
  nb : K.N B = x+z
  nc : K.N C = 3*(x+y)
  nu : K.N U = y+K.w*z
  link : A*(U*K.c U) = t-x
  a₀ : A ≠ 0
  b₀ : B ≠ 0
  c₀ : C ≠ 0
  u₀ : U ≠ 0

end ThreeCubesResearch.ICN.FullGrid
