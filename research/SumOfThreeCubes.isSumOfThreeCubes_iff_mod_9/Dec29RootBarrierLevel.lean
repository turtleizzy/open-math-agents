import Dec29RootBarrierIntegral
import Dec29FXMeshFamily

/-! The level equation of the rational center follows already from agreement on the progression of moduli. -/
namespace ThreeCubesResearch.RootBarrier

open Stride DyadicCount Seven FX.Mesh

def Centered (T : ℕ → Vec) :=
  ∃ (D : ℤ) (A : Vec) (E : ℕ), D≠0 ∧ 0< E ∧ ∀ r : ℕ, anchored D A T (1+E*r)

theorem of_progression {n D : ℤ} {A : Vec} {E : ℕ} {T : ℕ → Vec}
    (row : Row n T) (e : 0< E) (c : ∀ r, anchored D A T (1+E*r)) :
    Fixed n D A E T := by
  refine ⟨row,?_,e,c⟩
  let z := cube A-n*D^3
  let q := 1+E*z.natAbs
  have h : 0< q := by unfold q; omega
  have g : (q:ℤ)∣cube (D • T q)-cube A :=
    MeshSharp.cube_congr (fun i => c z.natAbs i)
  rw [cube_scale] at g
  have y := dvd_mul_of_dvd_right
    ((dvd_pow_self _ (by decide : 2≠0)).trans (row.precise q h)) (D^3)
  have u : (q:ℤ)∣z := by
    rw [show z=D^3*(cube (T q)-n)-(D^3*cube (T q)-cube A) by unfold z;ring]
    exact dvd_sub y g
  have b : z.natAbs< q := by
    have := Nat.le_mul_of_pos_left z.natAbs e
    unfold q;omega
  apply sub_eq_zero.mp
  exact MeshSharp.zero_of_small_dvd u (by rw [←Int.natCast_natAbs];exact_mod_cast b)

#print axioms of_progression

end ThreeCubesResearch.RootBarrier
