import Dec30QCRotorResid

/-! A short coefficient at a sufficiently large prime power forces agreement at a prescribed depth. -/
namespace ThreeCubesResearch.QC

namespace Rotor
open Filter Topology
noncomputable section
variable {k m : ℕ} {ε : ℝ}


open Stride DyadicCount FX.Mesh RootBarrier
variable {n D C : ℤ} {A U W Z : Vec} {F : ℕ → Vec} {J B Y r p q : ℕ}


variable {i : Fin 3} {s : ℤ} {e b : ℕ}

theorem Anchor.pass (f : Row n F) (a : Anchor n D A U B F)
    (hp : p.Prime) (pb : B=p^b) (pe : p^e ∣ B)
    (hs : s ≠ 0) (hf : factor A i ≠ 0)
    (d : (B:ℤ) ∣ s*factor A i*(A-D • U) i^5)
    (small : |s| *(|factor A i| *(p:ℤ)^(e*5)) < B) :
    (p:ℤ)^e ∣ A i-D*F (p^e) i := by
  have pp : 0 < B := pb.symm ▸ pow_pos hp.pos b
  have u : (p:ℤ)^(e*5) ∣ (A-D • U) i^5 := by
    rw [pb,Nat.cast_pow] at d small
    apply Block.cancel hp d (mul_ne_zero hs hf)
    rwa [abs_mul,mul_assoc]
  rw [pow_mul,IsIntegrallyClosed.pow_dvd_pow_iff (by decide : (5:ℕ)≠0)] at u
  have diff : (p:ℤ)^e ∣ U i-F (p^e) i := by
    have d := dvd_add ((Int.ofNat_dvd.mpr pe).trans (a.near i))
      (f.compatible _ _ (pow_pos hp.pos e) pp pe i)
    simpa only [Nat.cast_pow, sub_add_sub_cancel] using d
  change (p:ℤ)^e ∣ A i-D*U i at u
  rw [show A i-D*F (p^e) i = A i-D*U i+D*(U i-F (p^e) i) by ring]
  exact dvd_add u (dvd_mul_of_dvd_right diff _)

theorem thin {W : ℤ} {Q R Y m : ℕ} (hw : 0 ≤ W) (hq : W < Q) (hr : (m:ℤ)*W < R)
    (py : Y=Q*R) (size : |s| ≤ (R:ℤ)^2 ∨ |s| ≤ (m:ℤ)*(Q*Y)) :
    |s| *W < (Y:ℤ)^2 := by
  have pQ : (0:ℤ) < Q := hw.trans_lt hq
  have pR : (0:ℤ) < R := lt_of_le_of_lt (by positivity) hr
  have hQ : (Q:ℤ) ≤ Q^2 := le_self_pow₀ (by omega) (by decide)
  rw [py,Nat.cast_mul] at size ⊢
  rcases size with a | a
  · apply (mul_le_mul_of_nonneg_right a hw).trans_lt
    rw [mul_pow,mul_comm]
    exact mul_lt_mul_of_pos_right (hq.trans_le hQ) (by positivity)
  · apply (mul_le_mul_of_nonneg_right a hw).trans_lt
    rw [show (m:ℤ)*(Q*(Q*R))*W=(m*W)*(Q^2*R) by ring]
    exact (mul_lt_mul_of_pos_right hr (by positivity : 0 < (Q:ℤ)^2*R)).trans_eq (by ring)

#print axioms Anchor.pass
#print axioms thin

end
end Rotor

end ThreeCubesResearch.QC
