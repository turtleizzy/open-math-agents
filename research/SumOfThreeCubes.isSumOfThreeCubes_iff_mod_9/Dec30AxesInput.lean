import Dec30AxesTiny

/-! Separate the arithmetic inputs from the grid and interpolation proof. -/
namespace ThreeCubesResearch.Axes

open Stride Seven FX.Mesh RootBarrier Block Switch Ladder
variable {n D : ℤ} {p ℓ E B g b : ℕ} {A W : Vec} {T : ℕ → Vec}


/-- The geometric part of the proof needs only the primes. -/
structure Primes (p ℓ : ℕ) : Prop where
  left : p.Prime
  right : ℓ.Prime
  apart : p≠ℓ

theorem Twin.primes (u : Twin D A E p ℓ) : Primes p ℓ :=
  ⟨u.left.prime,u.right.prime,u.apart⟩

/-- The two consequences of elimination needed at a shared modulus. -/
structure Projection (A W : Vec) (B : ℕ) : Prop where
  noncube : coeff A 0≠0
  edge : ∀ {t : ℤ}, (B:ℤ)∣t*slope A W 1 → (B:ℤ)∣t*slope A W 2 → (B:ℤ)∣t*coeff A 0
  mark : ∀ {x y : ℤ}, Lattice A W B x y → ∃ z : ℤ, Mark A W B x y z

/-- A uniform test for all sufficiently large mixed powers. -/
def Tests (A : Vec) (T : ℕ → Vec) (E b p ℓ : ℕ) :=
  ∀ {K : ℤ}, 0≤ K → ∃ N : ℕ, ∀ X : ℕ, N≤ X → Smooth p ℓ X →
    Projection A (atPower T E b X) (X^(depth b)) ∧
    Unavailable b A (atPower T E b X) E X K

theorem tests (f : Fixed n D A E T) (w : Twin D A E p ℓ) (l : Frozen b D A T)
    (pb : 0< b) : Tests A T E b p ℓ := by
  intro K k
  obtain ⟨N,q⟩ := late f w l pb k
  refine ⟨N+1,fun X z v => ?_⟩
  obtain ⟨c,r⟩ := q X (by omega) v
  have xp : 0< X := by omega
  exact ⟨⟨c.noncube,fun h t => c.edge h t,fun a => Switch.mark c (by positivity) a⟩,r⟩

#print axioms tests

end ThreeCubesResearch.Axes
