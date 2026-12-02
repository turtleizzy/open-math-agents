import SquarefreeCubicExceptional

/-! # Preserving fixed divisors and squarefree quotients on a common lattice

Start with a primitive parameter where each cubic is a prescribed positive
factor times a squarefree integer. One can retain those factors, prescribed
residues of the quotients, and all small-prime avoidance on a new large box.
-/
namespace ThreeCubesResearch.SquarefreeCubicDeformation

open Finset PrimeDenominatorForms SquarefreeCubicCongruences SquarefreeCubicExceptional

theorem lift_quotient {c d f : ℤ} {T : ℕ} (ct : c ∣ (T : ℤ))
    (res : (f : ZMod (T^3)) = ((c*d : ℤ) : ZMod (T^3))) :
    ∃ w : ℤ, f = c*w ∧ (T : ℤ)^2 ∣ w-d := by
  have dv : ((T^3 : ℕ) : ℤ) ∣ f-c*d := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by simp [res])
  obtain ⟨j,hj⟩ := dv
  obtain ⟨k,hk⟩ := ct
  push_cast at hj
  refine ⟨d + k*(T : ℤ)^2*j,?_,⟨k*j,by ring⟩⟩
  linear_combination hj + (T:ℤ)^2*j*hk

theorem deform {k : ℕ} (hk : 0 < k) (a b c d : Fin k → ℤ)
    (lead : ∀ i, a i ≠ 0) (irr : ∀ i, Irreducible (polynomial (a i) (b i) (c i) (d i)))
    (U V : ℕ) (prim : U.Coprime V) (C : Fin k → ℕ) (D : Fin k → ℤ)
    (positive : ∀ i, 0 < C i) (base : ∀ i, form (a i) (b i) (c i) (d i) U V = C i * D i)
    (sq : ∀ i, Squarefree (D i).natAbs) (M L : ℕ) (hM : 0 < M) :
    ∃ (u v : ℕ) (W : Fin k → ℤ), L<u ∧ L<v ∧ u<2*v ∧ v<2*u ∧ u.Coprime v ∧
      u ≡ U [MOD M] ∧ v ≡ V [MOD M] ∧ ∀ i,
        form (a i) (b i) (c i) (d i) u v = C i * W i ∧
        Squarefree (W i).natAbs ∧ W i ≡ D i [ZMOD (M:ℤ)] ∧
        ∀ p : ℕ, p.Prime → p≤L → (p:ℤ) ∣ W i → (p:ℤ) ∣ D i := by
  classical
  let T := exceptional a*M*∏ i, C i
  have tpos : 0<T := Nat.mul_pos (Nat.mul_pos (exceptional_pos lead) hM) (prod_pos fun i _ => positive i)
  have mt : M ∣ T := (dvd_mul_left M _).trans (dvd_mul_right _ _)
  have ct (i : Fin k) : C i ∣ T := (Finset.dvd_prod_of_mem C (mem_univ i)).trans (dvd_mul_left ..)
  have ex : exceptional a ∣ T := (dvd_mul_right _ _).trans (dvd_mul_right _ _)
  have tc : T ∣ T^3 := dvd_pow_self T (by decide : 3 ≠ 0)
  obtain ⟨u,v,lu,lv,uv,vu,ru,rv,cp,all⟩ := simultaneous hk a b c d lead irr (pow_pos tpos 3)
    (ex.trans tc) U V (fun p hp _ h => hp.not_dvd_one (prim ▸ (Nat.dvd_gcd h.1 h.2))) L
  have values (i : Fin k) : ∃ w : ℤ, form (a i) (b i) (c i) (d i) u v = (C i:ℤ)*w ∧
      (T : ℤ)^2 ∣ w-D i := by
    apply lift_quotient (by exact_mod_cast ct i)
    rw [← base i]
    exact form_congr ru rv
  choose W eq diff using values
  refine ⟨u,v,W,lu,lv,uv,vu,cp,ru.of_dvd (mt.trans tc),rv.of_dvd (mt.trans tc),
    fun i => ⟨eq i,Nat.squarefree_iff_prime_squarefree.mpr ?_,?_,?_⟩⟩
  · intro p hp bad
    rw [← pow_two] at bad
    have pw : (p:ℤ)^2 ∣ W i := by exact_mod_cast Int.natCast_dvd.mpr bad
    by_cases pt : p ∣ T
    · have pd : (p:ℤ)^2 ∣ W i-D i := (pow_dvd_pow_of_dvd (by exact_mod_cast pt) 2).trans (diff i)
      have pd' : (p:ℤ)^2 ∣ D i := by simpa using dvd_sub pw pd
      have dn : p^2 ∣ (D i).natAbs := Int.natCast_dvd.mp (by exact_mod_cast pd')
      exact (Nat.squarefree_iff_prime_squarefree.mp (sq i)) p hp (by simpa [pow_two] using dn)
    · have pn : ¬p ∣ T^3 := fun h => pt (hp.dvd_of_dvd_pow h)
      have pf : (p:ℤ)^2 ∣ form (a i) (b i) (c i) (d i) u v := (eq i).symm ▸ dvd_mul_of_dvd_right pw _
      exact (all i).2.1 p hp pn (Int.natCast_dvd.mp (by exact_mod_cast pf))
  · apply Int.modEq_of_dvd
    have md := ((mt.trans (dvd_pow_self T (by decide : 2 ≠ 0))))
    have mz : (M:ℤ) ∣ (T:ℤ)^2 := by exact_mod_cast md
    have opposite : (M:ℤ) ∣ -(W i-D i) := dvd_neg.mpr (mz.trans (diff i))
    simpa only [neg_sub] using opposite
  · intro p hp pl pw
    by_cases pt : p ∣ T
    · have pz : (p:ℤ) ∣ (T:ℤ)^2 := by exact_mod_cast pt.trans (dvd_pow_self T (by decide : 2 ≠ 0))
      have pd := pz.trans (diff i)
      simpa using dvd_sub pw pd
    · have pn : ¬p ∣ T^3 := fun dv => pt (hp.dvd_of_dvd_pow dv)
      exact ((all i).2.2 p hp pn pl ((eq i).symm ▸ dvd_mul_of_dvd_right pw _)).elim

#print axioms lift_quotient
#print axioms deform
end ThreeCubesResearch.SquarefreeCubicDeformation
