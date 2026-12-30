import Mathlib

/-! Choosing the second multiplier by the two formal-group depths. -/

namespace ThreeCubesResearch.ICN.Kummer

private theorem chooseResidue {A D P : ℤ} (ha : 0 < A) (hd : 0 < D)
    (hle : D ≤ P) (cop : IsCoprime P A) (r : ℤ) :
    ∃ t : ℤ, A*P < t ∧ t ≤ 2*A*P ∧ t ≡ r [ZMOD A] ∧ P ∣ t-D := by
  obtain ⟨u,v,bez⟩ := cop
  let x := (u*(r-D))%A
  have hx : 0 ≤ x := Int.emod_nonneg _ ha.ne'
  have hx' : x+1 ≤ A := Int.lt_iff_add_one_le.mp (Int.emod_lt_of_pos _ ha)
  have hp : 0 < P := hd.trans_le hle
  refine ⟨A*P+D+P*x,by linarith [mul_nonneg hp.le hx],?_,?_,A+x,by ring⟩
  · nlinarith [mul_le_mul_of_nonneg_left hx' hp.le]
  · obtain ⟨q,hq⟩ := (Int.mod_modEq (u*(r-D)) A).dvd
    change u*(r-D) - x = A*q at hq
    apply Int.modEq_of_dvd
    refine ⟨P*q+v*(r-D)-P,?_⟩
    linear_combination P*hq - (r-D)*bez

theorem switch {A : ℕ} (ha : 0 < A) (r : ℤ)
    {S T : Finset ℕ} (h : S ⊆ T)
    (ht : ∀ p ∈ T, p.Prime) (hc : ∀ p ∈ T, p.Coprime A) :
    ∃ t : ℤ, (A:ℤ)*(∏ p ∈ T, (p:ℤ)) < t ∧
      t ≤ 2*A*(∏ p ∈ T, (p:ℤ)) ∧ t ≡ r [ZMOD A] ∧
      ∀ p ∈ T, ((p:ℤ) ∣ t ↔ p ∈ S) := by
  let D : ℕ := ∏ p ∈ S, p
  let P : ℕ := ∏ p ∈ T, p
  have hd : 0 < D := Finset.prod_pos fun p hp => (ht p (h hp)).pos
  have hle : D ≤ P := Finset.prod_le_prod_of_subset_of_one_le h (by intros; omega)
    (fun p hp _ => (ht p hp).one_le)
  have cop : P.Coprime A := Nat.Coprime.prod_left hc
  obtain ⟨t,hl,hu,hr,hp⟩ :=
    chooseResidue (by exact_mod_cast ha) (by exact_mod_cast hd) (Int.ofNat_le.mpr hle)
      cop.isCoprime r
  refine ⟨t,by simpa [P] using hl,by simpa [P] using hu,hr,?_⟩
  intro p hpt
  have pP : p ∣ P := Finset.dvd_prod_of_mem id hpt
  have htd : (p:ℤ) ∣ t-D := (Int.ofNat_dvd.mpr pP).trans hp
  constructor
  · intro d
    have dD : p ∣ D := Int.ofNat_dvd.mp (by simpa using dvd_sub d htd)
    by_contra out
    have pc : p.Coprime D := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes (ht p hpt) (ht q (h hq))).mpr (by rintro rfl; contradiction)
    exact (ht p hpt).not_dvd_one (pc.dvd_of_dvd_mul_left (by simpa using dD))
  · intro hps
    have pD : p ∣ D := Finset.dvd_prod_of_mem id hps
    simpa using dvd_add htd (Int.ofNat_dvd.mpr pD)

open Chebyshev Nat

theorem period (B : ℕ) :
    0 < lcmUpto (3*B) ∧ (∀ d : ℕ, 0 < d → d ≤ 3*B → d ∣ lcmUpto (3*B)) ∧
    Real.log (lcmUpto (3*B)) ≤ (Real.log 4 + 4) * (3*B:ℕ) := by
  refine ⟨lcmUpto_pos _,?_,?_⟩
  · intro d hd hB
    exact Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr ⟨hd,hB⟩)
  · rw [← psi_eq_log_lcmUpto]
    exact psi_le_const_mul_self (by positivity)

#print axioms switch
#print axioms period
end ThreeCubesResearch.ICN.Kummer
