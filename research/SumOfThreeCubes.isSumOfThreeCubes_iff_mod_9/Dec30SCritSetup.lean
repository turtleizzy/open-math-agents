import Dec30SCritMoment
import Dec30SCritTop
import Dec29SevenResonance

/-! A whole cube of compatible row gradients satisfies the hypotheses of
the clipped moment bound as soon as all of its observations obey a common
polynomial loss bound. -/
namespace ThreeCubesResearch.SCrit
open Stride FX.Mesh DyadicCount Finset

variable {n K : ℤ} {T : ℕ → Vec} {X : Vec} {q Q b N : ℕ} {S B : Bits}

theorem axis_unit (row : Row n T) (p : 0 < q) (good : q.Coprime (3*n.natAbs)) :
    UnitAt (axis T q) q := by
  obtain ⟨a,c,e⟩ : IsCoprime (3*n) (q:ℤ) := by
    simpa [Int.isCoprime_iff_nat_coprime,Int.natAbs_mul] using good.symm
  have d : (q:ℤ) ∣ cube (T q)-n :=
    (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans (row.precise q p)
  refine ⟨a • T q,?_⟩
  rw [show dot (a • T q) (axis T q)-1 = 3*a*(cube (T q)-n)-c*q by
    rw [← e]; simp [dot,axis,Grad,cube];ring]
  exact dvd_sub (dvd_mul_of_dvd_right d _) (dvd_mul_left ..)

theorem axis_parallel (row : Row n T) (p : 0 < Q) (d : q ∣ Q)
    (x : Ray (axis T Q) q X) : Seven.parallel q X (T q) := by
  have r : FX.Mesh.congr q (T Q) (T q) :=
    row.compatible q Q (Nat.pos_of_dvd_of_pos d p) p d
  obtain ⟨a,h⟩ := ray_iff.mp x
  refine ⟨3*a,fun i => ?_⟩
  rw [show X i-3*a*(T q i)^2 =
      X i-a*axis T Q i + 3*a*(Grad (T Q) i - Grad (T q) i) by simp [axis,Grad]; ring]
  exact dvd_add (h i) (dvd_mul_of_dvd_right (r.grad i) _)

namespace Dyadic

theorem setup_of_lower (row : Row n T) (bp : 0 < b) (pr : LC.primes S)
    (good : (LC.modAt b S).Coprime (3*n.natAbs)) (supply : cubeSet N B ⊆ S)
    (hk : 0 < K) (small : 64*K < threshold (N+1))
    (lower : ∀ x ⊆ S, ∀ v, v ≠ 0 → Seven.parallel (LC.modAt b x) v (T (LC.modAt b x)) →
      (LC.modAt b x:ℤ)^2 ≤ K*sz v^3) :
    Setup (axis T (LC.modAt b S)) (b:ℤ) S B N := by
  have p := LC.modAt.pos bp pr
  have u := axis_unit row p good
  refine ⟨by exact_mod_cast bp,pr,by rw [modAt_eq]; exact u,supply,?_⟩
  intro x hx
  rw [modAt_eq]
  have d := LC.modAt.dvd b hx
  exact no_gap (by exact_mod_cast Nat.pos_of_dvd_of_pos d p)
    (u.down (Int.natCast_dvd_natCast.mpr d)) hk small
    (fun v h n => lower x hx v n (axis_parallel row p d h))

#print axioms axis_unit
#print axioms axis_parallel
#print axioms setup_of_lower

end Dyadic
end ThreeCubesResearch.SCrit
