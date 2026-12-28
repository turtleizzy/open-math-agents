import Dec28EBGridCRT
import Dec28EBGridSharp
import Dec28EBGridPadic

namespace ThreeCubesResearch.FixedGrid

open NormGrid QuadraticAlgebra
variable {R : Type*} [CommRing R]

variable {n m : ℤ}

theorem Soluble.full [IsDomain R] {a b : R} (h : Soluble a b) (j : b≠0) : Full a b := by
  obtain ⟨A,B,x,y,z,e⟩ := h
  exact ⟨A,B,x,y,z,e,e.sound j⟩

theorem local_padic_iff (j : m≠0) :
    Local n m ↔ ∀ p : ℕ, ∀ [Fact p.Prime], Soluble (n:ℤ_[p]) m := by
  refine ⟨fun h => h.padic,?_⟩
  intro h M pos
  apply Full.soluble
  refine finite_all (m:=m) ?_ M pos
  intro p k hp _
  let : Fact p.Prime := ⟨hp⟩
  have u := (h p).full (by exact_mod_cast j)
  simpa only [map_intCast] using u.map (PadicInt.toZModPow k)

/-- All prime powers and all positive integer moduli admit the same
scalar precisely at the admissible signed levels. -/
theorem uniform_iff (n : ℤ) :
    Local n 27 ↔ ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]) := by
  refine ⟨fun h => h.admissible (by decide),?_⟩
  intro h M nz
  simpa using (uniform h M nz).soluble

theorem padic_iff (n : ℤ) :
    (∀ p : ℕ, ∀ [Fact p.Prime], Soluble (n:ℤ_[p]) 27) ↔
      ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]) := by
  simpa using (local_padic_iff (n:=n) (m:=27) (by decide)).symm.trans (uniform_iff n)

theorem away {p : ℕ} [hp : Fact p.Prime] (np : p≠3) (n : ℤ) :
    Full (n:ℤ_[p]) 1 := by
  suffices Soluble (n:ℤ_[p]) (↑(1:ℤ)) from
    Soluble.full (by simpa using this) one_ne_zero
  apply padic_of_powers
  intro k
  by_cases hk : k=0
  · subst k
    let f : ZMod (p^1) →+* ZMod (p^0) := ZMod.castHom (by simp) _
    have v := local_regular (n:=n) (k:=1) np (by decide)
    simpa only [map_intCast,map_one,Int.cast_one] using (v.map f).soluble
  simpa using (local_regular (n:=n) np hk).soluble

def Universal (m : ℤ) :=
  ∀ n : ℤ, ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]) → Local n m

theorem Universal.dvd (h : Universal m) : 27∣m :=
  optimal (h 3 (by decide)) (h 108 (by decide))

/-- 27 is the least positive scalar supporting every admissible
level in the simultaneous cubic norm equations. -/
theorem minimum : IsLeast {m : ℤ | 0<m ∧ Universal m} 27 := by
  refine ⟨⟨by decide,fun n => (uniform_iff n).mpr⟩,?_⟩
  intro a h
  have d := h.2.dvd
  have p := h.1
  omega

#print axioms uniform_iff
#print axioms padic_iff
#print axioms away
#print axioms minimum

end ThreeCubesResearch.FixedGrid
