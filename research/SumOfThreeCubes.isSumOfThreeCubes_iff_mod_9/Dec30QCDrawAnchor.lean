import Dec30QCKitChoose

/-! One rational point handles all exceptional primes at once. -/
namespace ThreeCubesResearch.QC

namespace Draw

open Stride

structure Anchor (m : ℤ) where
  B : ℕ
  x : ℤ
  y : ℤ
  c : ℤ
  d : ℤ
  pos : 0 < B
  nz : c ≠ 0
  hit : m*d^3=x^3+y^3+c^3
  cp : IsCoprime d (B:ℤ)
  dx : 2*c^2*x ∣ (B:ℤ)
  dy : 2*c^2*y ∣ (B:ℤ)
  dm : 3*m ∣ (B:ℤ)
  small : ∀ p : ℕ, 0 < p → p ≤ 30 → p ∣ B

theorem has_anchor {m : ℤ} (h : Kit.GoodTarget m) : Nonempty (Anchor m) := by
  let T : ℤ := (Nat.factorial 30 : ℕ)
  let R : ℤ := 6*m*T
  have t : T ≠ 0 := by unfold T; positivity
  have r : R ≠ 0 := by unfold R; exact mul_ne_zero (mul_ne_zero (by decide) h.1) t
  obtain ⟨d,A,b,cp,hit,cu⟩ :=
    UniformPrimeProgressions.finite_avoidance h.1 h.2 R.natAbs (by simpa using r)
  have nz (i) : A i ≠ 0 := fun e => Kit.gt_unit b (cu i) (e ▸ dvd_zero _)
  let W := R*A 2^2*A 0*A 1
  have nw : W ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero r
    (pow_ne_zero 2 (nz 2))) (nz 0)) (nz 1)

  have cR : IsCoprime R d := by
    simpa only [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast] using cp
  have cW : IsCoprime d W :=
    ((cR.symm.mul_right (cu 2).pow_right).mul_right (cu 0)).mul_right (cu 1)
  refine ⟨⟨W.natAbs,A 0,A 1,A 2,d,Int.natAbs_pos.mpr nw,nz 2,hit.symm,?_,?_,?_,?_,?_⟩⟩
  · simpa only [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast] using cW
  · exact Int.dvd_natAbs.mpr ⟨3*m*T*A 1,by unfold W R;ring⟩
  · exact Int.dvd_natAbs.mpr ⟨3*m*T*A 0,by unfold W R;ring⟩
  · exact Int.dvd_natAbs.mpr ⟨2*T*A 2^2*A 0*A 1,by unfold W R;ring⟩
  · intro p hp le
    apply Int.natCast_dvd.mp
    have u : (p:ℤ) ∣ T := Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial hp le)
    exact dvd_trans u ⟨6*m*A 2^2*A 0*A 1,by unfold W R;ring⟩

namespace Anchor
variable {m : ℤ} (A : Anchor m) {p : ℕ}

theorem ordinary (hp : p.Prime) (u : ¬p ∣ A.B) :
    30 ≤ p ∧ (m:ZMod p) ≠ 0 ∧ (A.c:ZMod p) ≠ 0 ∧ (2:ZMod p) ≠ 0 := by
  have miss (z : ℤ) (h : z ∣ (A.B:ℤ)) : (z:ZMod p) ≠ 0 := by
    intro e
    have t := dvd_trans ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp e) h
    exact u (Int.natCast_dvd_natCast.mp t)
  refine ⟨le_of_not_ge (fun h => u (A.small _ hp.pos h)),
    miss _ (dvd_trans (dvd_mul_left _ _) A.dm),
    miss _ (dvd_trans (show A.c ∣ 2*A.c^2*A.x from ⟨2*A.c*A.x,by ring⟩) A.dx),?_⟩
  simpa using miss 2 (dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) A.dx)

end Anchor

#print axioms has_anchor
#print axioms Anchor.ordinary

end Draw

end ThreeCubesResearch.QC
