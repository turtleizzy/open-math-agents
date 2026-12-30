import Dec30QCBandSparse

/-! Active primes bound the projection on any lift of the common rational tangent plane. -/
namespace ThreeCubesResearch.QC

namespace Band
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter
variable {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem anchor_cap (row : Row n T) (nc : ∀ z : ℤ, z^3 ≠ n)
    (f : Active T S) (dn : D ≠ 0) (eq : cube A=n*D^3) :
    ∃ K : ℤ, 0 < K ∧ ∀ q x, Supported S q →
      (∃ U, Rotor.Anchor n D A U q T ∧ (q:ℤ) ∣ x*polar (A-D • U) U) → (q:ℤ) ∣ x*K := by
  apply assemble
  intro p b
  obtain ⟨hp,t⟩ := f p b
  have v : ¬ MeshSharp.AtPrime T p D A := fun e => t ⟨D,A,dn,e⟩
  unfold MeshSharp.AtPrime at v
  push Not at v
  obtain ⟨j,r,h⟩ := v
  have nz : cube A ≠ 0 := by simpa [eq,eq_comm] using Rotor.nocube_scale nc dn 0
  have ne (z : ℤ) : cube A-z^3 ≠ 0 :=
    sub_ne_zero.mpr (fun y => Rotor.nocube_scale nc dn z (y.symm.trans eq))
  have k : Block.coeff A r ≠ 0 := mul_ne_zero (mul_ne_zero nz (ne _)) (ne _)
  let M := Block.coeff A r*(p:ℤ)^(j*5)
  have pn : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  refine ⟨M^2,sq_pos_of_ne_zero (mul_ne_zero k (pow_ne_zero _ pn)),?_⟩
  rintro q i x s d ⟨U,a,w⟩
  rw [sq,← mul_assoc]
  apply dvd_mul_of_dvd_left
  unfold M
  rw [← mul_assoc]
  by_cases sm : i ≤ j*5
  · exact dvd_mul_of_dvd_right (pow_dvd_pow _ sm) _
  have pe : p^j ∣ q := (pow_dvd_pow _ (by omega : j ≤ i)).trans d
  have g : ¬ (p:ℤ)^(j*5) ∣ (A-D • U) r^5 := by
    rw [pow_mul,IsIntegrallyClosed.pow_dvd_pow_iff (by decide : (5:ℕ)≠0)]
    exact Tunnel.defect.lift h row hp a s.pos pe
  apply Tunnel.replace_tail hp _ g
  have val : (q:ℤ) ∣ cube U-n :=
    (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans a.precise
  rw [← Nat.cast_pow]
  exact (Int.ofNat_dvd.mpr d).trans (Block.eliminate rfl eq a.plane val w r)

#print axioms anchor_cap
end
end Band

end ThreeCubesResearch.QC
