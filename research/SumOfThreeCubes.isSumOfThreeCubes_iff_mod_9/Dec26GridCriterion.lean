import Dec26GridHeight
import Dec26GridShort
import FormalConjectures.Wikipedia.SumOfThreeCubes

/-! An unconditional equivalence on each signed noncube.
The existence statement on the right is still open in general. -/
namespace ThreeCubesResearch.NormGrid
open EisensteinResidual QuadraticAlgebra SumOfThreeCubes

theorem short_lift {n z : ℤ} (hn : ¬∃ a : ℤ, a^3=n)
    {C : Eis} (he : C.re^3+C.im^3+z^3=n) :
    ∃ (q : Eis) (A : Vec ℤ) (B : Vec Eis) (s T : ℤ),
      Lift n q A B C z ∧ q.norm ≤ twistBound n ∧
      1 ≤ s ∧ |n| ≤ s^3 ∧ s^3 ≤ 8*|n| ∧
      0 < T ∧ T^6 ≤ C.norm ∧ Small B s T ∧ Box A s (1944*s^5*T) ∧
      C ∣ ev (z:Eis) B := by
  have hn0 : n ≠ 0 := fun h => hn ⟨0,by simp [h]⟩
  have hc : C ≠ 0 := by
    rintro rfl
    exact hn ⟨z,by simpa using he⟩
  obtain ⟨s,hs,hlo,hhi⟩ := scale_exists |n| (by have := abs_pos.mpr hn0; omega)
  obtain ⟨a,b,c,hb,hd,T,ht,hlt,h1,h2,h3⟩ := short_weighted s z hs C hc
  let B : Vec Eis := ⟨a,b,c⟩
  have hsmall : Small B s T := by
    refine ⟨max_le h1.1 h1.2,max_le h2.1 h2.2,?_⟩
    change s * max |c.re| |c.im| ≤ T
    rcases le_total |c.re| |c.im| with hl|hg
    · rw [max_eq_right hl]; exact h3.2
    · rw [max_eq_left hg]; exact h3.1
  obtain ⟨q,A,h,ha⟩ := lift_grid (B:=B) hn hc he hb hd
  exact ⟨q,A,B,s,T,h,twist_bound hs hlo hhi hc ht hlt hsmall h.col,
    hs,hlo,hhi,ht,hlt,hsmall,numerator_box hs hlo hc he ht hlt hsmall ha,hd⟩

def HasGrid (n : ℤ) : Prop :=
  ∃ (q : Eis) (A : Vec ℤ) (B : Vec Eis), q.norm ≤ twistBound n ∧ Grid n q A B

theorem pointwise {n : ℤ} (hn : ¬∃ a : ℤ, a^3=n) :
    IsSumOfThreeCubes n ↔ HasGrid n := by
  constructor
  · rintro ⟨x,y,z,he⟩
    obtain ⟨q,A,B,_,_,h,hq,_⟩ := short_lift (C:=pair x y) (z:=z) hn he.symm
    exact ⟨q,A,B,hq,(grid_iff n q A B).mpr ⟨pair x y,z,h⟩⟩
  · rintro ⟨q,A,B,_,h⟩
    obtain ⟨C,z,hh⟩ := (grid_iff n q A B).mp h
    exact ⟨C.re,C.im,z,hh.sound.symm⟩

theorem criterion :
    (∀ n : ℤ, IsSumOfThreeCubes n ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) ↔
    ∀ n : ℤ, ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) → (¬∃ a : ℤ, a^3=n) → HasGrid n := by
  constructor
  · exact fun h n ha hn => (pointwise hn).mp ((h n).mpr ha)
  · intro h n
    refine ⟨mod_9_of_isSumOfThreeCubes n,fun ha => ?_⟩
    by_cases hc : ∃ a : ℤ, a^3=n
    · obtain ⟨a,rfl⟩ := hc
      exact ⟨a,0,0,by simp⟩
    · exact (pointwise hc).mpr (h n ha hc)

#print axioms short_lift
#print axioms pointwise
#print axioms criterion
end ThreeCubesResearch.NormGrid
