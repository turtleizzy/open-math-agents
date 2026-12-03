import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

namespace ThreeCubesResearch.PureCubicFlexPlaneReturn

theorem symmetric_plane {R : Type*} [CommRing R] {a b θ A B k : R}
    (sq : b^2=A+B*θ) (level : 2*a*b^2=k) :
    A*((a+b)+(a-b))-2*B*(-θ*a)=k := by
  rw [sq] at level
  linear_combination level

theorem symmetric_residue :
    ∀ (A B k : ZMod 3), A-B=1 → k≠0 → A*(k+k)-2*B*k≠k := by decide

/-- The constant and linear coefficients in F₃[π]/(π³) suffice. -/
theorem mixed_compatibility (u v t k H J W : ZMod 3)
    (hu : u≠0) (hk : k≠0) (ht : t*u= -k)
    (h0 : W=(1-t)*(H-J)*u) (h1 : 0=(1-t)*(H-J)*v-H*t*u)
    (hr : W=(2*H+J)*k) (prim : H≠0 ∨ J≠0 ∨ W≠0) :
    H-J≠0 ∧ W≠0 ∧ u=k ∧ t= -1 := by
  have hd : H-J≠0 := by
    intro hh
    have hj : H=J := by linear_combination hh
    have hw : W=0 := by rw [h0,hh];ring
    have ht' : t≠0 := by intro h; exact hk (by simpa [h] using ht)
    have hn : H*t*u=0 := by rw [hh] at h1;linear_combination h1
    have hH : H=0 := ((mul_eq_zero.mp hn).resolve_right hu |> mul_eq_zero.mp).resolve_right ht'
    rcases prim with h|h|h
    · exact h hH
    · exact h (hj.symm.trans hH)
    · exact h hw
  have hW : W= -(H-J)*k := by rw [hr];linear_combination (H*k)*(by decide : (3:ZMod 3)=0)
  have hWn : W≠0 := hW ▸ mul_ne_zero (neg_ne_zero.mpr hd) hk
  have hv : (H-J)*(u-t*u+k)=0 := by linear_combination -h0+hW
  have hrel := (mul_eq_zero.mp hv).resolve_left hd
  have hue : u=k := by rw [ht] at hrel;linear_combination hrel-k*(by decide : (3:ZMod 3)=0)
  have htu : (t+1)*u=0 := by linear_combination ht+hue
  have htu0 := (mul_eq_zero.mp htu).resolve_right hu
  exact ⟨hd,hWn,hue,by linear_combination htu0⟩

theorem plane_chart {R : Type*} [CommRing R] (x y z H J k U V : R)
    (level : x^3+y^3+z^3=3*k) (plane : H*(x+z)+J*y=1)
    (hu : (x+z)*U=x+y+z) (hv : (x+z)*V=x-z) :
    (x+z)^3*(3*V^2-12*k*(H-J+J*U)^3-3+12*U-12*U^2+4*U^3)=0 := by
  let s:=x+z
  have hs : s*(H-J+J*U)=1 := by dsimp [s];linear_combination plane+J*hu
  have h0 : s*(U-1)=y := by dsimp [s];linear_combination hu
  have hpol : s^3*(3*V^2-12*k*(H-J+J*U)^3-3+12*U-12*U^2+4*U^3)=
      3*s*(s*V)^2-12*k*(s*(H-J+J*U))^3+s^3+4*(s*(U-1))^3 := by ring
  rw [hpol,hs,h0,show s*V=x-z by exact hv]
  dsimp [s];linear_combination 4*level

theorem cusp_coefficients {R : Type*} [CommRing R] (k h j π e X : R)
    (ram : π^3=3*e) :
    12*k*(h+j*(π*X))^3+3-12*(π*X)+12*(π*X)^2-4*(π*X)^3 =
    3*((4*k*h^3+1)+(12*k*h^2*j-4)*π*X+
       (12*k*h*j^2+4)*π^2*X^2+(12*k*j^3-4)*e*X^3) := by
  linear_combination (12*k*j^3-4)*X^3*ram

theorem cube_flex_residue :
    ∀ (k h : ZMod 3), k≠0 → h= -k → 4*k*h^3+1=0 := by decide

theorem source_coordinates {R : Type*} [CommRing R] (a b θ : R) :
    (a+b)+(a-b)+(-θ*a)=(2-θ)*a := by ring

theorem local_uniformizer {R : Type*} [CommRing R] (θ : R) (ht : θ^3=2) :
    (θ+1)^3=3*(1-(θ+1)+(θ+1)^2) := by linear_combination ht

theorem general_plane_chart {R : Type*} [CommRing R] (x y z a j m k U V : R)
    (level : x^3+y^3+z^3=3*k) (plane : (x+z)*(a+j*U+m*V)=1)
    (hu : (x+z)*U=x+y+z) (hv : (x+z)*V=x-z) :
    (x+z)^3*(3*V^2-12*k*(a+j*U+m*V)^3-3+12*U-12*U^2+4*U^3)=0 := by
  let s:=x+z
  have h0 : s*(U-1)=y := by dsimp [s];linear_combination hu
  have hpol : s^3*(3*V^2-12*k*(a+j*U+m*V)^3-3+12*U-12*U^2+4*U^3)=
      3*s*(s*V)^2-12*k*(s*(a+j*U+m*V))^3+s^3+4*(s*(U-1))^3 := by ring
  rw [hpol,plane,h0,show s*V=x-z by exact hv]
  dsimp [s];linear_combination 4*level

theorem general_normalization {R : Type*} [CommRing R] (H J L x y z U V : R)
    (hu : (x+z)*U=x+y+z) (hv : (x+z)*V=x-z) :
    (x+z)*(H+L-2*J+2*J*U+(H-L)*V)=2*(H*x+J*y+L*z) := by
  linear_combination 2*J*hu+(H-L)*hv

theorem tangent_partial {R : Type*} [CommRing R] (a j m k π e X V Z : R)
    (ram : π^3=3*e) :
    -12*k*j*π*(a*Z+j*π*X+m*V)^2+4*π*Z^2-8*π^2*X*Z+12*e*X^2=
    π*(-12*k*j*(a*Z+j*π*X+m*V)^2+4*Z^2-8*π*X*Z+4*π^2*X^2) := by
  linear_combination -4*X^2*ram

end ThreeCubesResearch.PureCubicFlexPlaneReturn
#print axioms ThreeCubesResearch.PureCubicFlexPlaneReturn.symmetric_plane
#print axioms ThreeCubesResearch.PureCubicFlexPlaneReturn.symmetric_residue
#print axioms ThreeCubesResearch.PureCubicFlexPlaneReturn.mixed_compatibility
#print axioms ThreeCubesResearch.PureCubicFlexPlaneReturn.plane_chart
#print axioms ThreeCubesResearch.PureCubicFlexPlaneReturn.cusp_coefficients
#print axioms ThreeCubesResearch.PureCubicFlexPlaneReturn.cube_flex_residue
#print axioms ThreeCubesResearch.PureCubicFlexPlaneReturn.source_coordinates
#print axioms ThreeCubesResearch.PureCubicFlexPlaneReturn.local_uniformizer

#print axioms ThreeCubesResearch.PureCubicFlexPlaneReturn.general_plane_chart
#print axioms ThreeCubesResearch.PureCubicFlexPlaneReturn.general_normalization
#print axioms ThreeCubesResearch.PureCubicFlexPlaneReturn.tangent_partial
