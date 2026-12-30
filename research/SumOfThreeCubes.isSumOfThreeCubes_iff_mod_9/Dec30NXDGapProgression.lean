import Dec30NXDGapResidue

/-! Choosing the auxiliary prime in one reduced class with arbitrarily large norm. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne

set_option maxHeartbeats 2000000

namespace DGap

variable {H : ℕ} {a m : ℤ}

theorem AP.next (s : AP H a m) : ∃ b r : ℤ, AP (H+1) b r := by
  obtain ⟨pos,cop,exc,g⟩ := s
  by_cases i : (H+1).Prime ∧ 3 < H+1
  · let q := H+1
    have h : q.Prime := i.1
    have j : 3 < q := i.2
    have k := (Nat.prime_iff_prime_int.mp h).coprime_iff_not_dvd.mpr (exc q h j (by omega))
    obtain ⟨c,w⟩ := exists_away h j
    obtain ⟨b,v,t⟩ := Solid.crt (k.symm.pow_right (n:=3)) a (1-2*(q:ℤ)^2*c)
    have y : IsCoprime (1-2*(q:ℤ)^2*c) (q:ℤ) := ⟨1,2*q*c,by ring⟩
    refine ⟨b,m*(q:ℤ)^3,by positivity,
      (Solid.cop_transfer v cop).mul_right (Solid.cop_transfer t y.pow_right),?_,?_⟩
    · intro p hp j' l d
      rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd d with e|e
      · exact exc p hp j' (by omega) e
      have f := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow e
      have z := (Nat.prime_dvd_prime_iff_eq hp h).mp (by exact_mod_cast f)
      omega
    intro p u
    obtain ⟨a,d,e⟩ := g p (v.trans (u.of_dvd (dvd_mul_right _ _)))
    refine ⟨a,d,?_⟩
    intro r hr w' l
    by_cases b' : r=q
    · subst r
      exact ⟨c,w,t.trans (u.of_dvd (dvd_mul_left _ _))⟩
    exact e r hr w' (by omega)
  refine ⟨a,m,pos,cop,fun p hp j l => exc p hp j (by omega),?_⟩
  intro p v
  obtain ⟨r,t,u⟩ := g p v
  refine ⟨r,t,?_⟩
  intro q h j l
  have k : q≠H+1 := by intro e;subst q;exact i ⟨h,j⟩
  exact u q h j (by omega)

theorem exists_ap (H : ℕ) : ∃ a m : ℤ, AP H a m := by
  induction H with
  | zero => exact ⟨_,_,start⟩
  | succ _ h => obtain ⟨_,_,s⟩ := h;exact s.next

theorem prime (H B : ℕ) : ∃ p : ℕ, p.Prime ∧ B < p ∧ Suitable H p := by
  obtain ⟨a,m,pos,cop,_,g⟩ := exists_ap H
  have v := Int.mod_modEq a m
  have c := Int.isCoprime_iff_nat_coprime.mp (Solid.cop_transfer v.symm cop)
  obtain ⟨p,b,h,e⟩ := Nat.forall_exists_prime_gt_and_modEq B
    (Int.natAbs_ne_zero.mpr pos.ne') c
  have j := Int.natCast_modEq_iff.mpr e
  rw [Int.natAbs_of_nonneg pos.le, Int.natAbs_of_nonneg (Int.emod_nonneg a pos.ne')] at j
  exact ⟨p,h,b,g _ (v.symm.trans j.symm)⟩

#print axioms prime

end DGap

end ThreeCubesResearch.NX
