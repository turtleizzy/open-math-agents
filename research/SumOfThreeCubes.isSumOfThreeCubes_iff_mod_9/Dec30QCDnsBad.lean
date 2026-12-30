import Dec30QCDnsRule

/-! Lifting the prescribed value at every prime dividing 630n. -/
namespace ThreeCubesResearch.QC

namespace Dns

open CubicPath PrimeDenominatorForms CubicValueCRT Spl

variable {n i j h k u v w a b c d s t : ℤ} {p M : ℕ}

theorem Chosen.bad (q : Chosen n i j) (hp : p.Prime) (hd : (p:ℤ) ∣ 630*n) (h : ℤ)
    (e : ℕ) : Represents (poly i j h) n (p^e) := by
  obtain ⟨s,t,w,f,g⟩ := q.one_value h
  have v := hd.trans g
  have c := transfer_coprime isCoprime_one_right v
  suffices z : ∃ b : ℤ, (p:ℤ)^e ∣ 1-w*b^3 by
    obtain ⟨b,a⟩ := z
    refine ⟨b*s,b*t,?_⟩
    rw [val,scaleF,f,Nat.cast_pow,show n-n*w*b^3=n*(1-w*b^3) by ring]
    exact dvd_mul_of_dvd_right a _
  by_cases t₀ : p=3
  · subst p
    have d : 9 ∣ 1-w := (dvd_mul_of_dvd_left (by decide : (9:ℤ) ∣ 630) n).trans g
    obtain ⟨b,_,a⟩ := CubicResidueLifts.at_three (by simpa using c) d e
    exact ⟨b,(pow_dvd_pow _ (by omega : e ≤ e+2)).trans a⟩
  obtain ⟨b,_,a⟩ := CubicResidueLifts.away_three hp t₀ c v e
  exact ⟨b,(pow_dvd_pow _ (by omega : e ≤ e+1)).trans a⟩

theorem eleven (hp : p.Prime) (h : ¬(p:ℤ) ∣ 630*n) : 11 ≤ p := by
  have d : ¬p ∣ 630 := fun g => h (dvd_mul_of_dvd_left (by exact_mod_cast g) _)
  by_contra! r
  interval_cases p <;> contradiction

theorem field (q : ∃ s t : ZMod p, F (i:ZMod p) j h s t=n) :
    Represents (poly i j h) n p := by
  obtain ⟨s,t,e⟩ := q
  obtain ⟨x,hx⟩ := ZMod.intCast_surjective s
  obtain ⟨y,hy⟩ := ZMod.intCast_surjective t
  refine ⟨x,y,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
  rw [val,Int.cast_sub,castF,hx,hy,e,sub_self]

#print axioms Chosen.bad
#print axioms eleven
#print axioms field

end Dns

end ThreeCubesResearch.QC
