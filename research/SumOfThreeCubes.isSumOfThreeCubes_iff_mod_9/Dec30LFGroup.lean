import Dec30LFUniform

/-! Uniform constants for arbitrary disjoint groups of bounded size and for bounded numbers of labels. -/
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

variable {k : ℕ} {a' b' x' y' z' : Labels k}


def Limited (τ : ℕ → Ray k) (κ : ℕ → ι) :=
  ∀ i, ∃ s : Finset (Ray k), s.card < k ∧ ∀ p : ℕ, p.Prime → κ p=i → τ p ∈ s

theorem Limited.fits {τ : ℕ → Ray k} (h : Limited τ κ) : Fits τ κ := by
  intro i
  obtain ⟨s,l,t⟩ := h i
  obtain ⟨d,g⟩ := common_ray s l
  exact ⟨d,fun p hp v => g _ (t p hp v)⟩

theorem grouped (h : GoodTarget n) (r : ℕ) :
    Fintype.card (Ray (r+1)) ≤ rayCount r ∧
    ∃ (τ : ℕ → Ray (r+1)) (C K : ℤ), 0 < C ∧ 0 < K ∧
      ∀ {ι : Type} (κ : ℕ → ι), Limited τ κ → ∃ T, Blocks n C κ T ∧ Estimate K κ T := by
  obtain ⟨τ,C,K,c,z,f⟩ := partitions (k:=r+1) h (by omega)
  exact ⟨ray_card _,τ,C,K,c,z,fun κ m => f κ m.fits⟩

def Width (r : ℕ) (κ : ℕ → ι) :=
  ∀ i, ∃ s : Finset ℕ, s.card ≤ r ∧ ∀ p : ℕ, p.Prime → κ p=i → p ∈ s

theorem Width.limited (τ : ℕ → Ray (k+1)) (h : Width k κ) : Limited τ κ := by
  intro i
  obtain ⟨s,l,t⟩ := h i
  exact ⟨s.image τ,Nat.lt_succ_of_le (card_image_le.trans l),fun p hp v =>
    mem_image_of_mem _ (t p hp v)⟩

theorem bounded_groups (h : GoodTarget n) (r : ℕ) :
    ∃ C K : ℤ, 0 < C ∧ 0 < K ∧
      ∀ {ι : Type} (κ : ℕ → ι), Width r κ → ∃ T, Blocks n C κ T ∧ Estimate K κ T := by
  obtain ⟨_,τ,C,K,c,z,f⟩ := grouped h r
  exact ⟨C,K,c,z,fun κ m => f κ (m.limited τ)⟩

theorem thirteen (h : GoodTarget n) :
    Fintype.card (Ray 3) ≤ 13 ∧
    ∃ (τ : ℕ → Ray 3) (C K : ℤ), 0 < C ∧ 0 < K ∧
      ∀ {ι : Type} (κ : ℕ → ι), Limited τ κ → ∃ T, Blocks n C κ T ∧ Estimate K κ T :=
  grouped h 2

#print axioms grouped
#print axioms bounded_groups
#print axioms thirteen

end
end ThreeCubesResearch.LF
