import Dec30QCTunnelVec

/-! Drop a scalar from a projected vector while keeping at least half the prime exponent. -/
namespace ThreeCubesResearch.QC

namespace Tunnel
open Stride DyadicCount Axes
noncomputable section
variable {n D K L H M C R : ℤ} {A U W Z : Vec} {F : ℕ → Vec} {p q X Y B N i j : ℕ}

variable {u v w : Pt} {a b c : ℤ}

variable {d : ℤ}

theorem reduce (hp : p.Prime) (dn : d ≠ 0) (le : |d| ≤ ((p^i:ℕ):ℤ)) :
    ∃ j k : ℕ, i=j+k ∧ i ≤ 2*k+1 ∧ |d| ≤ (↑(p^j:ℕ):ℤ)^2 ∧
      ((p^j:ℕ):ℤ) ≤ (p:ℤ)*|d| := by
  have pp := hp.pos
  have e : ∃ j : ℕ, |d| ≤ (↑(p^j:ℕ):ℤ)^2 :=
    ⟨i,le.trans (le_self_pow₀ (by exact_mod_cast (pow_pos pp i)) (by decide))⟩
  let j := Nat.find e
  have small : j ≤ i := Nat.find_min' e
    (le.trans (le_self_pow₀ (by exact_mod_cast (pow_pos pp i)) (by decide)))
  have h : 2*j ≤ i+1 ∧ (↑(p^j:ℕ):ℤ) ≤ (p:ℤ)*|d| := by
    by_cases h0 : j=0
    · rw [h0,pow_zero,Nat.cast_one]
      exact ⟨by omega,one_le_mul_of_one_le_of_one_le (by omega) (abs_pos.mpr dn)⟩
    have a := lt_of_not_ge (Nat.find_min e (show j-1 < j by omega))
    have b : p^((j-1)*2) < p^i := by
      rw [pow_mul]
      exact_mod_cast a.trans_le le
    have low := (Nat.pow_lt_pow_iff_right hp.one_lt).mp b
    refine ⟨by omega,?_⟩
    have c : (↑(p^(j-1):ℕ):ℤ) ≤ |d| :=
      (le_self_pow₀ (by exact_mod_cast (pow_pos pp (j-1))) (by decide : (2:ℕ) ≠ 0)).trans a.le
    rw [show p^j=p*p^(j-1) by rw [←pow_succ',Nat.sub_add_cancel (by omega)],Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left c (Int.natCast_nonneg _)
  exact ⟨j,i-j,by omega,by omega,Nat.find_spec e,h.2⟩

theorem single_axis (f : Row n F) (hp : p.Prime) (dn : d ≠ 0)
    (co : IsCoprime v.1 v.2)
    (h : cell A F (p^i) (d*v.1,d*v.2)) (small : len (d*v.1,d*v.2) ≤ (↑(p^i:ℕ):ℤ)) :
    ∃ k : ℕ, i ≤ 2*k+1 ∧ cell A F (p^k) v ∧ len v ≤ (p:ℤ)*(↑(p^k:ℕ):ℤ) := by
  have l := (left _).trans small
  have r := (right _).trans small
  have le : |d| ≤ (↑(p^i:ℕ):ℤ) := Axes.scalar_bound co l r
  obtain ⟨j,k,e,a,b,c⟩ := reduce hp dn le
  have eq : p^i=p^j*p^k := by rw [e,pow_add]
  let Z := F ((p^i)^2)
  have big : (↑((p^j)^2*(p^k)^2:ℕ):ℤ) ∣
      d*(v.1*RootBarrier.slope A Z 2-v.2*RootBarrier.slope A Z 1) := by
    rw [← mul_pow,← eq,mul_sub,← mul_assoc,← mul_assoc]
    exact h
  have s : Switch.Lattice A Z ((p^k)^2) v.1 v.2 :=
    Axes.cancel_prime hp (pow_mul p j 2).symm (pow_mul p k 2).symm dn
      (by rw [Nat.cast_pow]; exact b) big
  have pp := hp.pos
  have div : (p^k)^2 ∣ (p^i)^2 := pow_dvd_pow_of_dvd (Nat.pow_dvd_pow _ (by omega)) _
  have side (u : ℤ) (b : |d*u| ≤ (↑(p^i:ℕ):ℤ)) : |u| ≤ (p:ℤ)*(↑(p^k:ℕ):ℤ) := by
    rw [abs_mul,eq,Nat.cast_mul] at b
    apply le_of_mul_le_mul_left _ (abs_pos.mpr dn)
    exact b.trans ((mul_le_mul_of_nonneg_right c (Int.natCast_nonneg _)).trans_eq (by ring))
  refine ⟨k,a,?_,len_le (side _ l) (side _ r)⟩
  exact s.lower (dvd_refl _) (fun i => dvd_sub_comm.mp
    (f.compatible _ _ (by positivity) (by positivity) div i))

#print axioms single_axis

end
end Tunnel

end ThreeCubesResearch.QC
