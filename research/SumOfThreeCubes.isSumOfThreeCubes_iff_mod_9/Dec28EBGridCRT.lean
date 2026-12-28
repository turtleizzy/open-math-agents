import Dec28EBGridProd
import Dec28EBGridRegular
import Dec28EBGridThree
import Mathlib.Data.Nat.Factorization.Induction

namespace ThreeCubesResearch.FixedGrid

open NormGrid QuadraticAlgebra
variable {R : Type*} [CommRing R]

variable {n : ℤ}

theorem full_crt {u v : ℕ} (h : u.Coprime v) {m : ℤ}
    (a : Full (n:ZMod u) m) (b : Full (n:ZMod v) m) :
    Full (n:ZMod (u*v)) m := by
  let f := (ZMod.chineseRemainder h).symm.toRingHom
  have c : Full (n:ZMod u × ZMod v) m := a.prod b
  simpa only [map_intCast] using c.map f

theorem finite_all {m : ℤ} (h : ∀ (p k : ℕ), p.Prime → k≠0 →
    Full (n:ZMod (p^k)) m) (M : ℕ) (nz : M≠0) :
    Full (n:ZMod M) m := by
  induction M using Nat.recOnPrimePow with
  | zero => contradiction
  | one =>
    let f : ZMod 2 →+* ZMod 1 := ZMod.castHom (one_dvd 2) _
    have a : Full (n:ZMod 2) m := by simpa using h 2 1 Nat.prime_two (by decide)
    simpa only [map_intCast] using a.map f
  | prime_pow_mul a p k hp nd hk ih =>
    exact full_crt ((hp.coprime_iff_not_dvd.mpr nd).pow_left k)
      (h p k hp hk.ne') (ih (right_ne_zero_of_mul nz))

/-- A fixed scalar and no Eisenstein twist. Each solution also supplies
a residue representation of the original level. -/
theorem uniform {n : ℤ} (h : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]))
    (M : ℕ) (nz : M≠0) : Full (n:ZMod M) 27 := by
  suffices Full (n:ZMod M) (↑(27:ℤ)) by simpa using this
  refine finite_all (m:=27) ?_ M nz
  intro p k hp nk
  by_cases j : p=3
  · subst p
    simpa using full_three h k
  let : Fact p.Prime := ⟨hp⟩
  simpa using (local_regular (n:=n) j nk).times27

#print axioms uniform

end ThreeCubesResearch.FixedGrid
