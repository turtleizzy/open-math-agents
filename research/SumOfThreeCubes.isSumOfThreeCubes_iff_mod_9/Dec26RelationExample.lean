import Dec26InertRelations
import FixedCoordinateLocal

/-! A local and global separation that requires a product of cubic
symbols. The individual prime obstruction for two does not apply. -/
namespace ThreeCubesResearch.InertSymbol
open DyadicNorm

theorem support_2135 (p : ℕ) (hp : p.Prime) (sp : p%3=1) (dv : (p:ℤ)∣2135) :
    p=7 ∨ p=61 := by
  have hh : p∣5*(7*61) := by exact_mod_cast dv
  rcases hp.dvd_mul.mp hh with h5|h
  · have he := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h5
    omega
  exact (hp.dvd_mul.mp h).imp (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp
    (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp

theorem noncube_2135 (p : ℕ) (hp : p.Prime) (sp : p%3=1) (dv : (p:ℤ)∣2135) :
    ∀ u : ZMod p, u^3≠2 := by
  rcases support_2135 p hp sp dv with rfl|rfl <;> decide +kernel

theorem forced_2135 {x y : ℚ} (eq : x^3+y^3=2135) : 2∣x.den ∧ 2∣y.den := by
  have h : x^3+y^3=((2135:ℤ):ℚ) := by exact_mod_cast eq
  apply relation (l:=[5,5]) (by decide +kernel) (by decide +kernel) h
  · intro q hq
    obtain rfl : q=5 := by simpa using hq
    exact ⟨⟨by decide,rfl⟩,Or.inr (persists_of_small (by decide) (by decide) (by decide))⟩
  · intro p hp sp dv
    rcases support_2135 p hp sp dv with rfl|rfl
    · exact ⟨1,by decide +kernel⟩
    · exact ⟨11,by decide +kernel⟩

theorem separation_2135 :
    (23/2:ℚ)^3+(17/2:ℚ)^3=2135 ∧
    (∀ p : ℕ, ∀ [Fact p.Prime], ∃ x y : ℤ_[p], x^3+y^3=2135) ∧
    (∀ p : ℕ, p.Prime → p%3=1 → (p:ℤ)∣2135 → ∀ u : ZMod p, u^3≠2) ∧
    (∀ x y : ℚ, x^3+y^3=2135 → 2∣x.den ∧ 2∣y.den) := by
  refine ⟨by norm_num,?_,noncube_2135,fun _ _ => forced_2135⟩
  intro p _
  obtain ⟨a,b,he⟩ := FixedCoordinateLocal.local_pair (-2135) (by decide) (by decide +kernel) p
  exact ⟨-a,-b,by push_cast at he;linear_combination -he⟩

end ThreeCubesResearch.InertSymbol
