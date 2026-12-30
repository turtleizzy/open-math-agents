import Dec30QCRotorBudget

/-! Every modulus admits a compatible lift exactly on the tangent plane of one rational local center. -/
namespace ThreeCubesResearch.QC

namespace Rotor
open Filter Topology
noncomputable section
variable {k m : ℕ} {ε : ℝ}


open Stride DyadicCount FX.Mesh RootBarrier
variable {n D C : ℤ} {A U W Z : Vec} {F : ℕ → Vec} {J B Y r p q : ℕ}


variable {Q : ℕ}

theorem large_power (hp : p.Prime) (z : ℤ) : ∃ j : ℕ, z < ((p^j:ℕ):ℤ) := by
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt z.natAbs hp.one_lt
  refine ⟨j,(le_abs_self _).trans_lt ?_⟩
  rw [← Int.natCast_natAbs]
  exact_mod_cast hj

theorem plane_zero (h : Budget F D A Q C J) (hr : 0 < r) (hJ : J < B*r)
    (big : C*(B:ℤ)^4 < (r:ℤ)) (d : (r:ℤ)^2 ∣ Plane D A (F (B*r))) :
    Plane D A (F (B*r)) = 0 := by
  apply MeshSharp.zero_of_small_dvd d
  by_contra! bad
  have l : ((r:ℤ)^2)^3 ≤ C*((↑(B*r:ℕ):ℤ))^4 :=
    (pow_le_pow_left₀ (by positivity) bad 3).trans (h.plane _ hJ)
  have small : C*(B:ℤ)^4 < (r:ℤ)^2 := big.trans_le (le_self_pow₀ (by omega) (by decide))
  rw [Nat.cast_mul,mul_pow,← mul_assoc] at l
  exact l.not_gt ((mul_lt_mul_of_pos_right small (by positivity : 0 < (r:ℤ)^4)).trans_eq
    (by ring))

structure Anchor (n D : ℤ) (A U : Vec) (B : ℕ) (F : ℕ → Vec) : Prop where
  plane : polar (A-D • U) A = 0
  precise : (B:ℤ)^2 ∣ cube U-n
  near : ∀ i, (B:ℤ) ∣ U i-F B i

theorem anchor (f : Row n F) (h : Budget F D A Q C J) (hp : p.Prime)
    (c : MeshSharp.AtPrime F p D A) (hB : 0 < B) : ∃ U, Anchor n D A U B F := by
  obtain ⟨e,hg⟩ := large_power hp (max J (C*(B:ℤ)^4))
  let r := p^e
  have pr : 0 < r := pow_pos hp.pos _
  have pq : 0 < B*r := Nat.mul_pos hB pr
  have jr : J < r := by exact_mod_cast ((le_max_left _ _).trans_lt hg)
  have bj : J < B*r := jr.trans_le (Nat.le_mul_of_pos_left _ hB)
  have ma := c.lift (see f) hp e pq (dvd_mul_left _ _)
  have sm : C*(B:ℤ)^4 < (r:ℤ) := (le_max_right _ _).trans_lt hg
  have d := contact f pq (MeshSharp.cube_of_anchor c (see f) hp) (dvd_mul_left r B)
    (by simpa only [r,Nat.cast_pow] using ma)
  have z := plane_zero h pr bj sm d
  exact ⟨F (B*r), (mul_eq_zero.mp z).resolve_left (by decide),
    (see f).value_down pq (dvd_mul_right _ _),f.compatible B (B*r) hB pq (dvd_mul_right _ _)⟩

#print axioms anchor

end
end Rotor

end ThreeCubesResearch.QC
