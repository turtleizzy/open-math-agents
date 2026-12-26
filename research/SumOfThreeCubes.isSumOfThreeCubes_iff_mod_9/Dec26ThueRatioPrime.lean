import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! A prime of totally toric reduction for every different pair of
positive, coprime integer representatives of a ratio. -/

namespace ThreeCubesResearch.Dec26ThueRatioPrime

private theorem form_residue (u v q : ℕ) :
    (u%q)^2+(u%q)*(v%q)+(v%q)^2 ≡ u^2+u*v+v^2 [MOD q] :=
  (((Nat.mod_modEq u q).pow 2).add ((Nat.mod_modEq u q).mul (Nat.mod_modEq v q))).add
    ((Nat.mod_modEq v q).pow 2)

theorem good_prime {u v : ℕ} (h0 : 0<u) (h1 : 0<v) (hc : u.Coprime v) (ne : u≠v) :
    ∃ q : ℕ, q.Prime ∧ 3<q ∧ q ∣ u^2+u*v+v^2 ∧ ¬q∣u*v ∧
      (u : ZMod q)^3=(v : ZMod q)^3 := by
  let N := u^2+u*v+v^2
  have large : 3<N := by
    dsimp [N]
    rcases lt_or_gt_of_ne ne with h|h <;> nlinarith
  have noCommon (q : ℕ) (hq : q.Prime) (hu : q∣u) (hv : q∣v) : False :=
    hq.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hu hv)
  have odd : ¬2∣N := by
    intro h
    have r := (form_residue u v 2).trans (Nat.modEq_zero_iff_dvd.mpr h)
    have tab : ∀ a b : Fin 2, (a.val^2+a.val*b.val+b.val^2)%2=0 →
        a.val=0 ∧ b.val=0 := by decide +kernel
    obtain ⟨a,b⟩ := tab ⟨u%2,Nat.mod_lt _ (by decide)⟩
      ⟨v%2,Nat.mod_lt _ (by decide)⟩ (by exact r)
    exact noCommon 2 Nat.prime_two (Nat.dvd_iff_mod_eq_zero.mpr a) (Nat.dvd_iff_mod_eq_zero.mpr b)
  have nine : ¬9∣N := by
    intro h
    have r := (form_residue u v 9).trans (Nat.modEq_zero_iff_dvd.mpr h)
    have tab : ∀ a b : Fin 9, (a.val^2+a.val*b.val+b.val^2)%9=0 →
        a.val%3=0 ∧ b.val%3=0 := by decide +kernel
    obtain ⟨a,b⟩ := tab ⟨u%9,Nat.mod_lt _ (by decide)⟩
      ⟨v%9,Nat.mod_lt _ (by decide)⟩ (by exact r)
    change (u%9)%3=0 at a
    change (v%9)%3=0 at b
    exact noCommon 3 Nat.prime_three (by omega) (by omega)
  obtain ⟨q,hq,div,n3⟩ : ∃ q : ℕ, q.Prime ∧ q∣N ∧ q≠3 := by
    by_cases h : 3∣N
    · obtain ⟨k,hk⟩ := h
      obtain ⟨q,hq,hkq⟩ := Nat.exists_prime_and_dvd (show k≠1 by omega)
      refine ⟨q,hq,hk ▸ dvd_mul_of_dvd_right hkq _,?_⟩
      rintro rfl
      obtain ⟨t,ht⟩ := hkq
      exact nine ⟨t,by omega⟩
    · obtain ⟨q,hq,delta⟩ := Nat.exists_prime_and_dvd (show N≠1 by omega)
      exact ⟨q,hq,delta,fun hh => h (hh ▸ delta)⟩
  have n2 : q≠2 := fun h => odd (h ▸ div)
  let : Fact q.Prime := ⟨hq⟩
  have van : (u:ZMod q)^2+u*v+(v:ZMod q)^2=0 := by
    simpa [N] using (ZMod.natCast_eq_zero_iff N q).2 div
  refine ⟨q,hq,by have := hq.two_le; omega,div,?_,?_⟩
  · intro h
    rcases hq.dvd_mul.mp h with h|h
    · have hu := (ZMod.natCast_eq_zero_iff u q).2 h
      have hv : (v:ZMod q)^2=0 := by simpa [hu] using van
      exact noCommon q hq h ((ZMod.natCast_eq_zero_iff v q).1 (by simpa using hv))
    · have hv := (ZMod.natCast_eq_zero_iff v q).2 h
      have hu : (u:ZMod q)^2=0 := by simpa [hv] using van
      exact noCommon q hq ((ZMod.natCast_eq_zero_iff u q).1 (by simpa using hu)) h
  · linear_combination ((u:ZMod q)-v)*van

#print axioms good_prime
end ThreeCubesResearch.Dec26ThueRatioPrime
