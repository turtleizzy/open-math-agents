import Dec30LFBlocks

/-! At most four classes of primes suffice for a single row sharp on every single-class support. -/
namespace ThreeCubesResearch.LF

open Finset AddChar ZMod ComplexConjugate
open scoped Classical
set_option maxHeartbeats 1400000

noncomputable section

variable {q : ℕ} [NeZero q] {a b d t : ZMod q} {x y z r : ℤ} {v w u : Point q}

open Stride FX.Mesh DyadicCount LC

variable {n C M : ℤ} {j Q H : ℕ} {X Y Z W : Vec} {T : ℕ → Vec}

variable {V U : Vec} {L D B : ℕ}


open QC.Kit
variable {ι : Type} {κ : ℕ → ι}

theorem cover_blocks [Fintype ι] (S : ι → Set ℕ)
    (cover : ∀ p : ℕ, p.Prime → ∃ i, p ∈ S i)
    (rows : ∀ i, ∃ (C : ℤ) (T : ℕ → Vec), 0 < C ∧ QC.Kit.Row n (S i) T ∧ Sharp C (S i) T) :
    ∃ (κ : ℕ → ι) (C : ℤ) (T : ℕ → Vec), Blocks n C κ T := by
  obtain ⟨i₀,_⟩ := cover 2 Nat.prime_two
  let valid (p : ℕ) (i : ι) := p.Prime → p ∈ S i
  have pick (p) : ∃ i, valid p i := by
    by_cases h : p.Prime
    · obtain ⟨i,m⟩ := cover p h
      exact ⟨i,fun _ => m⟩
    exact ⟨i₀,fun x => (h x).elim⟩
  choose κ k using pick
  choose K U p r b using rows
  let c := 1 + ∑ i, K i
  have nn (i : ι) (_ : i ∈ Finset.univ) := (p i).le
  have t (i : ι) : K i ≤ c := by
    have u := single_le_sum nn (mem_univ i)
    unfold c
    omega
  have mono (i) (q : ℕ) (h : Over {p | κ p=i} q) : Over (S i) q := by
    refine ⟨h.1,fun l hl => ?_⟩
    rw [←show κ l=i from h.2 l hl]
    exact k l (Nat.prime_of_mem_primeFactors hl)
  refine ⟨κ,c,?_⟩
  apply combine U ((p i₀).trans_le (t i₀))
  · intro i
    exact ⟨fun q h => (r i).1 q (mono _ _ h),
      fun q l h d => (r i).2 q l (mono _ _ h) d⟩
  exact fun i q h => (b i q (mono _ _ h)).mono (t i)

theorem four_blocks (h : GoodTarget n) :
    ∃ (κ : ℕ → QC.Kit.Ray 2) (C : ℤ) (T : ℕ → Vec), Blocks n C κ T := by
  obtain ⟨b,_⟩ := get_base 2 1
  obtain ⟨F,hf,k⟩ := b.primitive_set h
  apply cover_blocks (fun d => (F d).places)
  · intro p hp
    obtain ⟨d,e⟩ := (b.place_tests F hf k).cover {p} (by simpa using hp) (by simp)
    exact ⟨d,e (by simp)⟩
  exact fun d => (F d).place_row (b.no_cube d)

#print axioms cover_blocks
#print axioms four_blocks

end
end ThreeCubesResearch.LF
