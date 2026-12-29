import Dec29FXBinary

/-!
The polynomial T^3 - 9*u*W*T + 9*u^2*V. Centering any other generator of a
locally isomorphic order preserves both coefficient divisibilities. This file
checks the algebraic identities and the integral reconstruction, not the
number-field existence or the local patching argument.
-/

namespace ThreeCubesResearch.FX.Binary

def det3 {R : Type*} [CommRing R] (a b c d e f g h i : R) : R :=
  a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)

def secondCoeff {R : Type*} [CommRing R] (p q a b c : R) : R :=
  3*a^2 + 4*a*c*p - b^2*p + 3*b*c*q + c^2*p^2

def constantCoeff {R : Type*} [CommRing R] (p q a b c : R) : R :=
  -a^3 - 2*a^2*c*p + a*b^2*p - 3*a*b*c*q - a*c^2*p^2
    + b^3*q - b*c^2*p*q - c^3*q^2

theorem generator_charpoly {R : Type*} [CommRing R] (p q a b c T : R) :
    det3 (T-a) (q*c) (q*b) (-b) (T-a-p*c) (q*c-p*b) (-c) (-b) (T-a-p*c) =
    T^3 - (3*a+2*c*p)*T^2 + secondCoeff p q a b c*T + constantCoeff p q a b c := by
  unfold det3 secondCoeff constantCoeff
  ring

theorem center_dvd {R : Type*} [CommRing R] [IsDomain R]
    {u W V a b c : R} (h3 : (3:R) ≠ 0) (h : 3*a+2*c*(9*u*W) = 0) :
    9*u ∣ secondCoeff (9*u*W) (9*u^2*V) a b c ∧
    9*u^2 ∣ constantCoeff (9*u*W) (9*u^2*V) a b c := by
  have ha : a = -6*c*u*W := by
    apply mul_left_cancel₀ h3
    linear_combination h
  rw [ha]
  constructor
  · refine ⟨-3*c^2*u*W^2 - b^2*W + 3*b*c*u*V,?_⟩
    unfold secondCoeff
    ring
  · refine ⟨6*c^3*u*W^3 - 6*c*b^2*W^2 + 9*b*c^2*u*W*V
      + b^3*V - 9*c^3*u^2*V^2,?_⟩
    unfold constantCoeff
    ring

theorem monic_disc {u W V N : ℤ} (hu : u ≠ 0) :
    disc 1 0 (-(9*u*W)) (9*u^2*V) = 729*u^3*(u^3-N) ↔
    N = u^3 + 3*u*V^2 - 4*W^3 := by
  have he :
      disc 1 0 (-(9*u*W)) (9*u^2*V) - 729*u^3*(u^3-N) =
        729*u^3*(N - (u^3 + 3*u*V^2 - 4*W^3)) := by
    unfold disc
    ring
  rw [← sub_eq_zero, he, mul_eq_zero, sub_eq_zero]
  simp [hu]

theorem even_reconstruction {n u W V : ℤ}
    (h : n = 2*(u^3 + 3*u*V^2 - 4*W^3)) :
    (u+V)^3 + (u-V)^3 + (-2*W)^3 = n := by
  rw [h]
  ring

theorem odd_reconstruction {n u W V : ℤ} (hu : u % 2 = 1)
    (h : 4*n = u^3 + 3*u*V^2 - 4*W^3) :
    ∃ x y z : ℤ, x^3 + y^3 + z^3 = n := by
  have hv : V % 2 = 1 := by
    by_contra bad
    obtain ⟨a,ha⟩ : ∃ a : ℤ, u=2*a+1 := ⟨u/2,by omega⟩
    obtain ⟨b,hb⟩ : ∃ b : ℤ, V=2*b := ⟨V/2,by omega⟩
    rw [ha,hb] at h
    have he : 1 = 2*(2*n-4*a^3-6*a^2-3*a-12*a*b^2-6*b^2+2*W^3) := by
      linear_combination -h
    omega
  let x := (u+V)/2
  let y := (u-V)/2
  have hx : x+y = u := by unfold x y; omega
  have hy : x-y = V := by unfold x y; omega
  refine ⟨x,y,-W,?_⟩
  have hp := pair x y (-W)
  rw [hx,hy,neg_neg,← h] at hp
  omega

#print axioms generator_charpoly
#print axioms center_dvd
#print axioms monic_disc
#print axioms even_reconstruction
#print axioms odd_reconstruction

end ThreeCubesResearch.FX.Binary
