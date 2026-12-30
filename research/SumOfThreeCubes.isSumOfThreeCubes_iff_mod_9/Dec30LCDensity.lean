import Dec30LCTranslate

/-! An exact finite-average condition suffices to conclude a representation from critical height. -/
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

/-- Only one finite average per scale is required. The lower bound
on the common multiplier may depend on the scale and the sample. -/
def Density (n : ℤ) (T : ℕ → Vec) : Prop :=
  ∀ m : ℕ, ∃ (A : Finset ℕ) (R : ℕ), (∀ y ∈ A, Eligible n y) ∧
    ∀ r : ℕ, Eligible n r → R ≤ r → 4*(∑ y ∈ A, away n T m (y*r)) < A.card

theorem frequent (row : Row n T) (slow : Slow 1 3 T) (no : ¬ IsSumOfThreeCubes n) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ (A₀ : Finset α) (base : α → ℕ),
      (∀ y ∈ A₀, Eligible n (base y)) → ∀ R : ℕ, ∃ r : ℕ, Eligible n r ∧ R ≤ r ∧
        A₀.card ≤ 4 * ∑ y ∈ A₀, away n T m (base y*r) := by
  let w := 16+(excluded n).card
  have f : 16 ≤ w := by unfold w; omega
  have h : (excluded n).card ≤ 2^(w^2) :=
    (show (excluded n).card ≤ w by unfold w; omega).trans
      ((le_self_pow₀ (by omega : 1 ≤ w) (by decide : (2:ℕ) ≠ 0)).trans Nat.lt_two_pow_self.le)
  refine ⟨65536+w^4,?_⟩
  intro m hm A₀ base ok R
  have g : 65536 ≤ m := by omega
  have t : w^4 ≤ m^3 := (show w^4 ≤ m by omega).trans (le_self_pow₀ (by omega) (by decide))
  obtain ⟨j,b,d,v,x⟩ := zone_exists row slow no g (R+A₀.sup base)
  have k (y) (i : y ∈ A₀) : base y ≤ 2^b :=
    (le_sup (f:=base) i).trans ((show A₀.sup base ≤ b by omega).trans Nat.lt_two_pow_self.le)
  obtain ⟨r,u,l,_,e⟩ := x.translate row no g f h t ok k
  exact ⟨r,u,(show R ≤ 660*b by omega).trans (Nat.lt_two_pow_self.le.trans l),e⟩

theorem represents_of_density (row : Row n T) (slow : Slow 1 3 T)
    (h : Density n T) : IsSumOfThreeCubes n := by
  by_contra no
  obtain ⟨m,t⟩ := frequent (α:=ℕ) row slow no
  obtain ⟨A,R,e,g⟩ := h m
  obtain ⟨r,u,l,y⟩ := t m le_rfl A id e R
  exact (g r u l).not_ge y

#print axioms frequent
#print axioms represents_of_density

end
end ThreeCubesResearch.LC
