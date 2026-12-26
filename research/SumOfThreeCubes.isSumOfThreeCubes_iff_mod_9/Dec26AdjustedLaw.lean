import Dec26AdjustedJacobi

/-! A finite cubic product law allowing a common factor between the
rational argument and the norm of a primary Eisenstein integer. -/
namespace ThreeCubesResearch.AdjustedCubic
open EisensteinResidual QuadraticAlgebra CubicLocal CubicPower CubicJacobi
open PrimeImage DyadicNorm EisensteinCube

variable {S : Finset ℕ} {C : Eis} {m p : ℕ}

lemma unit_law (hs : ∀ q∈S, Nat.Prime q) (hn : N C=1)
    (hi : 3∣C.im) : Law S m C := by
  have hu : IsUnit C := isUnit_iff_norm_isUnit.mpr
    (Int.isUnit_iff.mpr (by simpa using Int.natAbs_eq_iff.mp hn))
  have hr : C.im=0 := by
    obtain ⟨u,rfl⟩ := hu
    have h := unit_cases u
    simp only [List.mem_cons,List.not_mem_nil,Prod.mk.injEq,or_false] at h
    rcases h with h|h|h|h|h|h <;> omega
  refine ⟨fun _ => 1,?_,by simp⟩
  intro q hq
  have hq' := hs q hq
  have nd : ¬q∣N C := by rw [hn];exact hq'.not_dvd_one
  have hv := scalar hq' (mt Int.natCast_dvd.mp nd) hr
  simpa only [one_pow] using (regular_rule (m:=m) nd hv)

lemma factor_law (hs : ∀ q∈S, Nat.Prime q) (hm : m≠0) (cover : Covers S m)
    (hp : p.Prime) (mem : p∈S) (sp : p%3=1) (dv : p∣N C) :
    ∃ A B : Eis, C=A*B ∧ N A=p ∧ (3:ℤ)∣A.im ∧ Law S m A := by
  let : Fact p.Prime := ⟨hp⟩
  have dt : 3∣Fintype.card (ZMod p)-1 := by rw [ZMod.card];omega
  obtain ⟨χ,ho⟩ := MulChar.exists_mulChar_orderOf (ZMod p) dt primitive_root
  let P := jacobiSum χ χ
  have hn : P.norm=(p:ℤ) := norm_sum ho
  have hi : (3:ℤ)∣P.im := im_three (ho ▸ pow_orderOf_eq_one χ) dt
  have ha := jacobi_law hs hm cover mem sp ho
  obtain ⟨B,h|h⟩ := factor_primary (Nat.prime_iff_prime_int.mp hp) P C hn (Int.natCast_dvd.mpr dv)
  · exact ⟨P,B,h,jacobi_norm ho,hi,ha⟩
  · exact ⟨star P,B,h,by rw [N_star];exact jacobi_norm ho,by simpa using hi,ha.conj⟩

theorem primary_law {C : Eis} (hs : ∀ q∈S, Nat.Prime q) (hm : m≠0) (cover : Covers S m)
    (h3 : ¬3∣C.norm) (hi : 3∣C.im)
    (good : ∀ p : ℕ, p.Prime → p∣N C → p∈S ∧ p%3=1) :
    Law S m C := by
  by_cases hn : N C=1
  · exact unit_law hs hn hi
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
  obtain ⟨mem,sp⟩ := good p hp hd
  obtain ⟨A,B,e,ha,ia,la⟩ := factor_law hs hm cover hp mem sp hd
  have a3 : ¬3∣A.norm := fun h => h3 (by rw [e,map_mul];exact dvd_mul_of_dvd_left h _)
  have b3 : ¬3∣B.norm := fun h => h3 (by rw [e,map_mul];exact dvd_mul_of_dvd_right h _)
  have ib : 3∣B.im := im_cancel ia (by rw [←e];exact hi) a3
  have db : N B ∣ N C := by rw [e,N_mul];exact dvd_mul_left _ _
  have nb : N B≠0 := Int.natAbs_ne_zero.mpr (fun h => b3 (h.symm ▸ dvd_zero _))
  have lawB : Law S m B := primary_law hs hm cover b3 ib
    (fun q hq hv => good q hq (dvd_trans hv db))
  rw [e]
  exact Law.mul hs (ha.symm ▸ hp.ne_zero) nb la lawB
termination_by N C
decreasing_by
  rw [e,N_mul,ha]
  simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt (Nat.pos_of_ne_zero nb)

theorem complete_law (hm : m≠0) (ad : Admissible C) :
    Law (m.primeFactors ∪ (N C).primeFactors) m C := by
  have nc : N C≠0 := Int.natAbs_ne_zero.mpr (fun h => ad.unit (h.symm ▸ dvd_zero _))
  refine primary_law ?_ hm Finset.subset_union_left ad.unit ad.primary ?_
  · intro q hq
    rcases Finset.mem_union.mp hq with h|h <;> exact Nat.prime_of_mem_primeFactors h
  intro q hq d
  exact ⟨Finset.mem_union.mpr (Or.inr (Nat.mem_primeFactors.mpr ⟨hq,d,nc⟩)),
    ad.split hq (Int.natCast_dvd.mpr d)⟩

#print axioms complete_law

end ThreeCubesResearch.AdjustedCubic
