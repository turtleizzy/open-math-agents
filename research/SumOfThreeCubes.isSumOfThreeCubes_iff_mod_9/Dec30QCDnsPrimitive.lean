import Dec30QCDnsMod
import Dec30QCLineCRT

/-! Lift a primitive modular pair while making the first entry large. -/
namespace ThreeCubesResearch.QC

namespace Dns

open CubicPath PrimeDenominatorForms CubicValueCRT Spl

variable {n i j h k u v w a b c d s t : ℤ} {p M : ℕ}

theorem positive_lift (a : ℤ) (hd : 0 < d) : ∃ v : ℤ, 0 < v ∧ v ≡ a [ZMOD d] := by
  have e := le_mul_of_one_le_left (show 0 ≤ |a|+1 by have := abs_nonneg a; omega)
    (show 1 ≤ d by omega)
  have g := neg_le_abs a
  exact ⟨a+d*(|a|+1),by omega,Int.modEq_iff_dvd.mpr ⟨-(|a|+1),by ring⟩⟩

theorem primitive (hd : 0 < d)
    (hp : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ d → (p:ℤ) ∣ a → (p:ℤ) ∣ b → False)
    (L : ℕ) :
    ∃ u v : ℤ, (L:ℤ) < u ∧ 0 < v ∧ IsCoprime u v ∧
      u ≡ a [ZMOD d] ∧ v ≡ b [ZMOD d] := by
  obtain ⟨v,hv,gv⟩ := positive_lift b hd
  let r : ∀ p : ℕ, ZMod p := fun p => if (a:ZMod p)=0 then 1 else 0
  obtain ⟨t,g,h⟩ := Line.choose_res (s:=v.natAbs.primeFactors) (q:=fun p => p)
    (fun _ hp => Nat.prime_of_mem_primeFactors hp) (fun p _ => ⟨1,(pow_one _).symm⟩)
    r (L+a.natAbs)
  have ht : (L:ℤ)+|a| < t := by rw [Nat.cast_add,Int.natCast_natAbs] at g; exact g
  have k := le_mul_of_one_le_left (show 0 ≤ t by have := abs_nonneg a; omega)
    (show 1 ≤ d by omega)
  refine ⟨a+d*t,v,by have := neg_le_abs a; omega,hv,?_,
    Int.modEq_iff_dvd.mpr ⟨-t,by ring⟩,gv⟩
  apply IsCoprime.symm
  apply Line.pair_cop
  intro p pp pc q
  have pd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp pc
  have m := Nat.mem_primeFactors.mpr ⟨pp,Int.natCast_dvd.mp pd,
    mt Int.natAbs_eq_zero.mp hv.ne'⟩
  push_cast at q
  rw [h p m] at q
  unfold r at q
  split at q
  · rename_i e
    rw [e,mul_one,zero_add] at q
    have b' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp q
    apply hp p pp b' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e)
    simpa using dvd_add (b'.trans (Int.modEq_iff_dvd.mp gv)) pd
  · rename_i e
    rw [mul_zero,add_zero] at q
    exact e q

#print axioms primitive

end Dns

end ThreeCubesResearch.QC
