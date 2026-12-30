import Dec30LCDensity

/-! A finite-density reduction for the original signed theorem. The general density claim remains an explicit hypothesis. -/
namespace ThreeCubesResearch.LC

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {α β γ : Type} {s d h k t m r a b j i K R L B : ℕ}
variable {I J A S D : Finset ℕ}

open Stride FX.Mesh DyadicCount

variable {q p w : ℕ} {n z : ℤ} {T : ℕ → Vec} {X Y Z : Vec}

open SCrit SCrit.Dyadic

variable {A₀ : Finset α} {base : α → ℕ} {E : Finset ℕ} {N Q : ℕ}

open SumOfThreeCubes

variable {P : Finset ℕ} {u : ℕ}

open RootBarrier
variable {c d r₀ : ℕ}

def Critical (n : ℤ) : Prop :=
  ∃ T : ℕ → Vec, Row n T ∧ Slow 1 3 T

def DensityClaim (n : ℤ) : Prop :=
  ∀ T : ℕ → Vec, Row n T → Slow 1 3 T → Density n T

theorem constant_works (v : IsSumOfThreeCubes n) :
    ∃ T : ℕ → Vec, Row n T ∧ Slow 1 3 T ∧ Density n T := by
  obtain ⟨x,y,z,e⟩ := v
  let V : Vec := ![x,y,z]
  have eq : cube V=n := e.symm
  have r : Row n (fun _ => V) := ⟨fun _ _ _ _ _ _ => by simp,fun _ _ => by simp [eq]⟩
  have h := sz_nonneg V
  refine ⟨_,r,⟨sz V^3,0,?_⟩,?_⟩
  · intro q p
    have u : (1:ℤ) ≤ q := by exact_mod_cast p
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ u)
  intro m
  let L := (2:ℤ)^(4*height m)*sz V^3
  refine ⟨{1},L.natAbs,?_,?_⟩
  · intro q hq
    rw [mem_singleton.mp hq]
    exact ⟨by decide,Nat.coprime_one_left _⟩
  intro t h p
  have x : (1:ℤ) ≤ t := by exact_mod_cast h.pos
  have g : Good n (fun _ => V) (height m) t :=
    ⟨V,⟨fun _ => by simp,r.precise _ h.pos⟩,
      (show L ≤ (t:ℤ) by omega).trans (le_self_pow₀ x (by decide))⟩
  simp [away,g]

theorem critical_of_rep (v : IsSumOfThreeCubes n) : Critical n := by
  obtain ⟨T,r,s,_⟩ := constant_works v
  exact ⟨T,r,s⟩

theorem critical_iff (d : DensityClaim n) : Critical n ↔ IsSumOfThreeCubes n := by
  refine ⟨?_,critical_of_rep⟩
  rintro ⟨T,r,s⟩
  exact represents_of_density r s (d T r s)

theorem with_density_iff (n : ℤ) :
    (∃ T : ℕ → Vec, Row n T ∧ Slow 1 3 T ∧ Density n T) ↔ IsSumOfThreeCubes n := by
  refine ⟨?_,constant_works⟩
  rintro ⟨T,r,s,h⟩
  exact represents_of_density r s h

theorem criterion :
    (∀ n : ℤ, IsSumOfThreeCubes n ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) ↔
    ∀ n : ℤ, ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) →
      ∃ T : ℕ → Vec, Row n T ∧ Slow 1 3 T ∧ Density n T := by
  refine ⟨fun h n e => constant_works ((h n).mpr e),?_⟩
  intro f n
  exact ⟨mod_9_of_isSumOfThreeCubes n,fun e => (with_density_iff n).mp (f n e)⟩

#print axioms critical_iff
#print axioms with_density_iff
#print axioms criterion

end
end ThreeCubesResearch.LC
