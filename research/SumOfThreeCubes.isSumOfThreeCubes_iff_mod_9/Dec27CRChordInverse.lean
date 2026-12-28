import Dec27CRChordBase

/-! The inverse at direction (u,-u,1) amounts to one quartic. -/
namespace ThreeCubesResearch.CubicReturn.Chord

def From (u x y z : ℚ) : Prop :=
  ∃ a b c m : ℚ, m=u^2*(a+b)+c ∧ m=u*(a^2-b^2)+c^2 ∧
    x=a+(1-3*m)*u ∧ y=b-(1-3*m)*u ∧ z=c+(1-3*m)

def quartic (s d z u : ℚ) := 3*(s*u^2+z)^2-4*s*d*u+1-4*z^2

theorem inverse (u x y z : ℚ) :
    From u x y z ↔ quartic (x+y) (x-y) z u=0 := by
  constructor
  · rintro ⟨a,b,c,m,e,f,rfl,rfl,rfl⟩
    have r : (a+(1-3*m)*u+(b-(1-3*m)*u))*u^2+(c+(1-3*m))=1-2*m := by
      linear_combination -e
    unfold quartic
    rw [r]
    linear_combination 4*f+8*(1-3*m)*e
  intro h
  let m := (1-((x+y)*u^2+z))/2
  let k := 1-3*m
  refine ⟨x-k*u,y+k*u,z-k,m,?_,?_,?_,?_,?_⟩
  · unfold k m
    ring
  · unfold k m
    unfold quartic at h
    linear_combination h/4
  · unfold k
    ring
  · unfold k
    ring
  · unfold k
    ring

def eqn (s d z a b : ℤ) : Prop :=
   3*(s*a^2+z*b^2)^2-4*s*d*a*b^3+(1-4*z^2)*b^4=0

theorem fraction {a b : ℤ} (hb : b≠0) (x y z : ℤ) :
    From ((a:ℚ)/b) x y z ↔ eqn (x+y) (x-y) z a b := by
  rw [inverse]
  have k : (b:ℚ)≠0 := by exact_mod_cast hb
  let G := 3*((x+y)*a^2+z*b^2)^2-4*(x+y)*(x-y)*a*b^3+(1-4*z^2)*b^4
  have e : quartic ((x:ℚ)+y) ((x:ℚ)-y) z ((a:ℚ)/b)*(b:ℚ)^4=G := by
    unfold quartic G
    push_cast
    field_simp
    ring
  rw [←mul_eq_zero_iff_right (pow_ne_zero 4 k),e]
  exact Int.cast_eq_zero

#print axioms inverse
#print axioms fraction

end ThreeCubesResearch.CubicReturn.Chord
