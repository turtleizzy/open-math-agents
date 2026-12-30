import Dec29ICNSexticLine

/-! A Pell action preserving an integral first mark on the diagonal cubic. -/

namespace ThreeCubesResearch.ICN.Pell

variable {R : Type*} [CommRing R]

def K (n c : R) := 4*c^6-n^2
def T (n c r : R) := K n c*r+6*c^6
def quad (n c r S : R) := K n c*r^2+12*c^6*r+12*c^6-3*S^2

theorem norm (n c r S : R) :
    (T n c r)^2-3*K n c*S^2-12*c^6*(n^2-c^6) = K n c*quad n c r S := by
  unfold T quad K
  ring

theorem seed (n c : R) :
    (6*c^6)^2-3*K n c*(2*c^3)^2 = 12*c^6*(n^2-c^6) := by
  unfold K
  ring

theorem move {n c a b : R} (hu : a^2-3*K n c*b^2=1) :
    let t := 6*c^6*a+3*K n c*(2*c^3)*b
    let s := 2*c^3*a+6*c^6*b
    t^2-3*K n c*s^2 = 12*c^6*(n^2-c^6) := by
  dsimp only
  linear_combination (((6*c^6)^2-3*K n c*(2*c^3)^2))*hu + seed n c

theorem recover [IsDomain R] {n c r S : R} (hK : K n c ≠ 0)
    (h : (T n c r)^2-3*K n c*S^2=12*c^6*(n^2-c^6)) :
    quad n c r S = 0 := by
  apply mul_left_cancel₀ hK
  rw [← norm,h,sub_self,mul_zero]

theorem marks [IsDomain R] {n c r S u v : R}
    (hc : c ≠ 0) (h2 : (2:R) ≠ 0)
    (hu : 2*c^2*u = S-n*r) (hv : 2*c^2*v = S+n*r)
    (hq : quad n c r S = 0) :
    u^3 + (n-u^3) = n*1^3 ∧
    v^3 + (n-u^3) = n*(r+1)^3 ∧
    c^2*(v-u) = n*r := by
  refine ⟨by ring,?_,?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 3 (mul_ne_zero h2 (pow_ne_zero 2 hc)))
    unfold quad K at hq
    linear_combination
      ((2*c^2*v)^2+(2*c^2*v)*(S+n*r)+(S+n*r)^2)*hv -
      ((2*c^2*u)^2+(2*c^2*u)*(S-n*r)+(S-n*r)^2)*hu -
      2*n*r*hq
  · apply mul_left_cancel₀ h2
    linear_combination hv-hu

theorem chord_eq [IsDomain R] {n c r u v : R}
    (hr : r ≠ 0) (hn : n ≠ 0)
    (hc : c^2*(v-u)=n*r)
    (h : v^3 + (n-u^3) = n*(r+1)^3) :
    v^2+v*u+u^2=c^2*((r+1)^2+(r+1)+1) := by
  apply mul_left_cancel₀ (mul_ne_zero hn hr)
  linear_combination c^2*h-(v^2+v*u+u^2)*hc

#print axioms norm
#print axioms seed
#print axioms move
#print axioms recover
#print axioms marks
#print axioms chord_eq

end ThreeCubesResearch.ICN.Pell
