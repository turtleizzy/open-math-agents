import Dec26CubicBalance

/-! Rational cubic reciprocity with respect to any nonzero primary
Eisenstein integer, including nonprimitive composite arguments. -/
namespace ThreeCubesResearch.CubicLocal
open EisensteinResidual QuadraticAlgebra CubicJacobi DyadicNorm EisensteinCube
open InertResidualFactors
variable {C : Eis} {l : List ℕ}

theorem split_factor {p : ℕ} (hp : p.Prime) (sp : p%3=1)
    (r : Regular l C) (good : Cubes l C) (hd : (p:ℤ)∣C.norm) :
    ∃ A B : Eis, C=A*B ∧ 1<A.norm.natAbs ∧ (3:ℤ)∣A.im ∧ Balanced l A := by
  let : Fact p.Prime := ⟨hp⟩
  have dv : 3∣Fintype.card (ZMod p)-1 := by rw [ZMod.card];omega
  obtain ⟨χ,ho⟩ := MulChar.exists_mulChar_orderOf (ZMod p) dv primitive_root
  let P := jacobiSum χ χ
  have hn : P.norm=(p:ℤ) := norm_sum ho
  have he : χ^3=1 := ho ▸ pow_orderOf_eq_one χ
  have hi : (3:ℤ)∣P.im := im_three he dv
  have hdiv : P.norm ∣ C.norm := hn.symm ▸ hd
  have ha : Balanced l P := jacobi_balanced sp ho (r.of_dvd hdiv) (good p hp sp hd)
  have hbig : 1<P.norm.natAbs := by rw [hn,Int.natAbs_natCast];exact hp.one_lt
  have prime := prime_of_norm (z:=P) (hn.symm ▸ Nat.prime_iff_prime_int.mp hp)
  have hd' : P ∣ C * star C := by
    rw [← algebraMap_norm_eq_mul_star]
    obtain ⟨a,ha⟩ := hd
    rw [ha, ← hn, map_mul, algebraMap_norm_eq_mul_star]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  rcases prime.dvd_or_dvd hd' with ⟨B,hB⟩|⟨B,hB⟩
  · exact ⟨P,B,hB,hbig,hi,ha⟩
  · refine ⟨star P,star B,?_,by simpa using hbig,?_,ha.conj⟩
    · simpa only [star_star,star_mul'] using congrArg star hB
    · simpa using hi


theorem remove (r : Regular l C) (good : Cubes l C)
    (h3 : ¬3∣C.norm) (hn : C.norm.natAbs≠1) :
    ∃ A B : Eis, C=A*B ∧ 1<A.norm.natAbs ∧ (3:ℤ)∣A.im ∧ Balanced l A := by
  by_cases cop : IsCoprime C.re C.im
  · obtain ⟨p,hp,hpc⟩ := Nat.exists_prime_and_dvd hn
    have hd := Int.natCast_dvd.mpr hpc
    have h0 : p%3 ≠ 0 := by
      intro h
      have ht : (3:ℤ)∣(p:ℤ) := by exact_mod_cast Nat.dvd_of_mod_eq_zero h
      exact h3 (dvd_trans ht hd)
    have h2 : p%3≠2 := by
      intro h
      apply (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mp (inert_coprime hp h cop)
      rw [norm_formula] at hd
      exact hd
    exact split_factor hp (by omega) r good hd
  obtain ⟨p,hp,⟨a,ha⟩,⟨b,hb⟩⟩ := common_prime cop
  let P : Eis := ⟨p,0⟩
  let B : Eis := ⟨a,b⟩
  have e : C=P*B := by ext <;> simp [P,B,ha,hb]
  have hd : P.norm ∣ C.norm := by rw [e,map_mul];exact dvd_mul_right _ _
  refine ⟨P,B,e,?_,dvd_zero _,scalar_balanced (r.of_dvd hd) rfl⟩
  simpa [P,norm_formula] using one_lt_pow₀ hp.one_lt (by decide : (2:ℕ)≠0)

theorem primary_reciprocity {C : Eis} (r : Regular l C) (good : Cubes l C)
    (h3 : ¬3∣C.norm) (hi : 3∣C.im) : Balanced l C := by
  by_cases hs : C.norm.natAbs=1
  · have hu : IsUnit C := isUnit_iff_norm_isUnit.mpr
      (Int.isUnit_iff.mpr (by simpa using Int.natAbs_eq_iff.mp hs))
    apply scalar_balanced r
    obtain ⟨u,rfl⟩ := hu
    have h := unit_cases u
    simp only [List.mem_cons,List.not_mem_nil,Prod.mk.injEq,or_false] at h
    rcases h with h|h|h|h|h|h <;> omega
  obtain ⟨A,B,e,big,hi',ha⟩ := remove r good h3 hs
  have hd : B.norm ∣ C.norm := by rw [e,map_mul];exact dvd_mul_left _ _
  have n3 : ¬3∣A.norm := fun h => h3 (by rw [e,map_mul];exact dvd_mul_of_dvd_left h _)
  have n3' : ¬3∣B.norm := fun h => h3 (dvd_trans h hd)
  have hiB := im_cancel hi' (show 3∣(A*B).im by rw [←e];exact hi) n3
  have hb := primary_reciprocity (r.of_dvd hd) (good.of_dvd hd) n3' hiB
  rw [e]
  exact ha.mul hb
termination_by C.norm.natAbs
decreasing_by
  rw [e,map_mul,Int.natAbs_mul]
  have nz : B.norm≠0 := fun he => n3' (he.symm ▸ dvd_zero _)
  simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right big (Int.natAbs_pos.mpr nz)

end ThreeCubesResearch.CubicLocal
