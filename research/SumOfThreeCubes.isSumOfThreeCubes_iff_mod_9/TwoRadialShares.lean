import Mathlib.Tactic

/-! The scalar cube test for a switch between two rational-flex radial planes. -/
namespace ThreeCubesResearch.TwoRadialShares

def value {K : Type*} [CommRing K] (a v : K) := a^3+v^3+(1-a-v)^3

theorem quadratic {K : Type*} [CommRing K] (a v : K) :
    value a v=3*(1-a)*v^2-3*(1-a)^2*v+(1-a)^3+a^3 := by
  dsimp [value];ring

theorem discriminant {K : Type*} [CommRing K] (a : K) :
    (-3*(1-a)^2)^2-4*(3*(1-a))*((1-a)^3+a^3)=
      -3*(1-a)*((1-a)^3+4*a^3) := by ring

theorem cube_test {K : Type*} [CommRing K] {a v n : K} :
    (∃ x y z : K, x=a*(x+y+z) ∧ z=v*(x+y+z) ∧ x^3+y^3+z^3=n) ↔
    ∃ s : K, s^3*value a v=n := by
  constructor
  · rintro ⟨x,y,z,hx,hz,hn⟩
    let s := x+y+z
    have hx' : a*s=x := hx.symm
    have hz' : v*s=z := hz.symm
    have hy' : (1-a-v)*s=y := by dsimp [s];linear_combination hx+hz
    refine ⟨s,?_⟩
    calc
      _ = (a*s)^3+((1-a-v)*s)^3+(v*s)^3 := by dsimp [value];ring
      _ = n := by rw [hx',hy',hz',hn]
  · rintro ⟨s,hn⟩
    refine ⟨a*s,(1-a-v)*s,v*s,by ring,by ring,?_⟩
    dsimp [value] at hn;linear_combination hn

/-- A triple intersection requires the cubic's Hessian coefficient to vanish.
The two homogeneous candidate lines in the value coordinates are explicit. -/
theorem hessian_factor {K : Type*} [CommRing K] (L M N U : K) :
    (3*L*M^2-6*N^2*U)^2-3*M^3*(3*L^2*M) =
      36*N^2*U*(N^2*U-L*M^2) := by ring

theorem zero_coordinate_factor {K : Type*} [CommRing K] (a b : K) :
    (a^3+b^3)^2-(a^2+b^2)*(a^2-b^2)^2 = a^2*b^2*(a+b)^2 := by ring

theorem tangent_model {K : Type*} [CommRing K] {x y z a b c N : K}
    (eq : (a^2*x+b^2*y+c^2*z)^3=N^2*(x^3+y^3+z^3)) :
    let T := x+y+z
    let V := z
    let W := x-y
    let M := a^2-b^2
    let L := (a^2+b^2)*(T-V)+2*c^2*V
    (L+M*W)^3=2*N^2*((T-V)^3+4*V^3+3*(T-V)*W^2) := by
  dsimp
  linear_combination 8*eq

#print axioms tangent_model
#print axioms hessian_factor
#print axioms cube_test
end ThreeCubesResearch.TwoRadialShares
