import Dec30QCDnsBad

/-! Arbitrary unit numerators at primes away from 630n. -/
namespace ThreeCubesResearch.QC

namespace Dns

open CubicPath PrimeDenominatorForms CubicValueCRT Spl

variable {n i j h k u v w a b c d s t : ℤ} {p M : ℕ}

def diag (n : ℤ) : Point ℤ := ![n,0,0,n^3]

theorem diag_val (n u v : ℤ) : value (diag n) u v=n*(u^3+n^2*v^3) := by
  simp [diag,value,form]
  ring

theorem field_diag (hp : p.Prime) (hz : ¬(p:ℤ) ∣ 630*n) (hc : IsCoprime (p:ℤ) k) :
    Represents (diag n) k p := by
  let : Fact p.Prime := ⟨hp⟩
  have a := eleven hp hz
  have h₉ : (9:ZMod p) ≠ 0 := by
    exact_mod_cast Sft.small_ne a (i:=9) (by decide) (by decide)
  have r : (n:ZMod p) ≠ 0 :=
    fun m => hz (dvd_mul_of_dvd_right ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp m) _)
  have g : (0:ZMod p)*0 ≠ 9*n*n^3 := by
    rw [zero_mul]
    exact (mul_ne_zero (mul_ne_zero h₉ r) (pow_ne_zero 3 r)).symm
  obtain ⟨x,y,e⟩ := BinaryCubicValues.of_hessian a (Or.inr (Or.inl g))
    ((ZMod.coe_int_isUnit_iff_isCoprime k p).mpr hc).ne_zero
  obtain ⟨u,f⟩ := ZMod.intCast_surjective x
  obtain ⟨v,l⟩ := ZMod.intCast_surjective y
  refine ⟨u,v,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
  rw [diag_val]
  push_cast
  rw [f,l]
  unfold BinaryCubicValues.form at e
  linear_combination -e

theorem cp_three (hm : IsCoprime (M:ℤ) (630*n)) : IsCoprime (M:ℤ) 3 :=
  hm.of_isCoprime_of_dvd_right (dvd_mul_of_dvd_left (by decide : (3:ℤ) ∣ 630) _)

theorem prescribed (hm : M ≠ 0) (hn : IsCoprime (M:ℤ) (630*n))
    (hk : IsCoprime (M:ℤ) k) : ∃ u v : ℤ, n*(u^3+n^2*v^3) ≡ 3*k [ZMOD (M:ℤ)] := by
  have h := (cp_three hn).mul_right hk
  suffices a : Represents (diag n) (3*k) M by
    obtain ⟨u,v,b⟩ := a
    rw [diag_val] at b
    exact ⟨u,v,Int.modEq_iff_dvd.mpr b⟩
  apply of_local hm h
  intro p hp hd
  have d : (p:ℤ) ∣ M := by exact_mod_cast hd
  have g : ¬(p:ℤ) ∣ 630*n :=
    fun z => (Nat.prime_iff_prime_int.mp hp).not_isUnit (hn.isUnit_of_dvd' d z)
  have hl := eleven hp g
  rw [if_neg (by omega : p ≠ 3)]
  exact field_diag hp g (h.of_isCoprime_of_dvd_left d)

#print axioms field_diag
#print axioms prescribed

end Dns

end ThreeCubesResearch.QC
