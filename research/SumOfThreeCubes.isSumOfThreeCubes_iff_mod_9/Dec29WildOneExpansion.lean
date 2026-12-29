import Dec29WildOneCusp

/-! Lifting the cusp root twice and expanding the original equation. -/
namespace ThreeCubesResearch.WildOne

local notation "F" => ZMod 3
variable {O K : Type*} [CommRing O] [IsDomain O] [CommRing K] [IsDomain K] [CharP K 3]

namespace Data

variable {J : Jet O K} {A B V N : O}

theorem lift [ValuationRing K] (h : Data J A B V N) :
    ∃ H R W : O, J.e (J.r H) = 0 ∧ J.e (J.r R) = 0 ∧ J.e (J.r W) = 0 ∧
      A = H^3 * B + J.p^2 * R ∧ V = -H^2 * B + J.p * W := by
  obtain ⟨z, hz, ha, hv, hd⟩ := h.direction
  obtain ⟨H, hH⟩ := J.surj z
  subst z
  have hr : J.p^2 ∣ A - H^3 * B := by
    apply J.lift_two
    · rw [map_sub, map_mul, map_pow, ha, sub_self]
    · rw [map_sub, J.prod, map_pow, J.cube, zero_mul, add_zero, hd, sub_self]
  have hw : J.p ∣ V + H^2 * B := by
    rw [← J.ker, map_add, map_mul, map_pow, hv]
    ring
  obtain ⟨R, hR⟩ := hr
  obtain ⟨W, hW⟩ := hw
  refine ⟨H, R, W, hz, ?_, ?_, by linear_combination hR, by linear_combination hW⟩
  · obtain ⟨u, v, ht⟩ := h.a3
    obtain ⟨i, j, hj⟩ := J.zero H hz
    apply J.third (u := u - i^3*B) (v := v - j * (H^2 + H*(J.p*i) + (J.p*i)^2) * B)
    rw [← hR, ht, hj]
    ring
  · have hu := congrArg J.d hW
    rw [map_add, J.first, J.prod, map_pow] at hu
    rw [← hu, map_add, map_add, map_mul, map_pow, map_mul, hz, h.b0, h.v1]
    ring

end Data

def corr (p H B R W : O) : O :=
  8*H^3*R - (1+2*H^2)^2*B + 4*p*(1+H^2)^2*W

def unitTerm (H R W : O) : O := 4*(R^2-(1+H^2)*W^2)

omit [IsDomain O] in
theorem expand (p H B R W : O) (hp : p^2 = 3) :
    scaled p (H^3*B+p^2*R) B (-H^2*B+p*W) =
    p^2 * (B^2 * corr p H B R W + p^2 * (B * unitTerm H R W) + p * (4*W^3)) := by
  unfold scaled corr unitTerm
  linear_combination (4*p*H^2*B*W*(p*W-H^2*B))*hp

#print axioms Data.lift
#print axioms expand

end ThreeCubesResearch.WildOne
