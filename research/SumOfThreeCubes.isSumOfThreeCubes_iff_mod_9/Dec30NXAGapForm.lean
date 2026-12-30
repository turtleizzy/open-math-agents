import Dec30NXAGapHesse

/-! An explicit cubic norm carrying a rational point and a unit cube residue. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne DGap

set_option maxHeartbeats 2000000

namespace AGap

section
variable {R : Type*} [CommRing R]

def L (a c : R) := a^3+4*c^3
def K (a c t : R) := 3*(t^2+4*a*c)
def U (r t : R) := 16*r^2+3*t^2
def B (a c t : R) := L a c * U (L a c) (K a c t*t)
def P (a c t k : R) := k^3*B a c t

theorem norm (a c t k : R) :
    NormAtTwo.form (k*K a c t*a) (2*k*L a c) (k*K a c t*c)=P a c t k := by
  have e (l m : R) :
      NormAtTwo.form (k*m*a) (2*k*l) (k*m*c) - k^3*l*U l (m*t) =
      k^3*m^3*(L a c-l)+k^3*m^2*l*(m-K a c t) := by
    unfold NormAtTwo.form U L K
    ring
  unfold P B
  exact sub_eq_zero.mp (by simpa [mul_assoc] using e (L a c) (K a c t))

theorem pair (a c t k : R) :
    P a c t k=k*L a c * U (k*L a c) (k*K a c t*t) := by
  unfold P B U
  ring

end

theorem base {p : ℕ} [Fact p.Prime] (j : 3<p) :
    ∃ a c t w : ZMod p, w≠0 ∧ B a c t=w^3 := by
  obtain ⟨u,v,f⟩ := hesse j
  have z : (2:ZMod p)≠0 := by simpa using small_unit 2 (by decide) (by omega : 2<p)
  have b : (3:ZMod p)≠0 := by simpa using small_unit 3 (by decide) (by omega : 3<p)
  have w : (6:ZMod p)≠0 := by
    rw [show (6:ZMod p)=2*3 by ring]
    exact mul_ne_zero z b
  by_cases i : L u v=0
  · have uv : u*v= -1 := by
      unfold L at i
      apply mul_left_cancel₀ w
      linear_combination i-f
    have vn : v≠0 := by intro e;rw [e,mul_zero] at uv;exact neg_ne_zero.mpr one_ne_zero uv.symm
    have un : u≠0 := by intro e;rw [e,zero_mul] at uv;exact neg_ne_zero.mpr one_ne_zero uv.symm
    refine ⟨v,0,0,u^2*v,mul_ne_zero (pow_ne_zero _ un) vn,?_⟩
    unfold B U L
    unfold L at i
    linear_combination v^3*(4*v^3-u^3)*i
  have e : K u v 2=2*L u v := by
    unfold K L
    linear_combination -2*f
  refine ⟨u,v,2,4*L u v,?_,?_⟩
  · rw [show (4:ZMod p)=2^2 by ring]
    exact mul_ne_zero (pow_ne_zero _ z) i
  unfold B U
  rw [e]
  ring

#print axioms norm
#print axioms base

end AGap

end ThreeCubesResearch.NX
