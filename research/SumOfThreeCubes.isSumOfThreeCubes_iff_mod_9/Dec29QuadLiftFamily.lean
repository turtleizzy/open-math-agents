import Dec29QuadLiftSamples

/-! One family indexed by every positive modulus, with compatibility under divisibility. -/
namespace ThreeCubesResearch.QuadLift

open Stride Splice

structure Family (n D : ℤ) (A : Vec) (C : ℤ) (T : ℕ → Vec) : Prop where
  pos : 0< C
  compatible : ∀ q r : ℕ, 0< q → 0< r → q∣r → ∀ i, (q:ℤ)∣T r i-T q i
  accurate : ∀ q : ℕ, 0< q → (q:ℤ)^2∣cube (T q)-n
  plane : ∀ q : ℕ, 0< q → polar (T q) A=n*D^2
  data : ∀ q : ℕ, 0< q → ∃ (g B : ℕ) (t : ℤ),
    Cut D q g B ∧ D∣t-1 ∧ (B:ℤ)∣t^2-disc D ∧ Classes n D A g B t (T q) ∧
      Box (C*q*B.sqrt) (T q)

variable {n D : ℤ} {A : Vec}

theorem Good.all (h : Good n D A) :
    ∃ (C : ℤ) (T : ℕ → Vec), Family n D A C T := by
  let Q (q : ℕ) := max 1 q
  have eq (q : ℕ) (p : 0< q) : Q q=q := max_eq_right p
  have v (q : ℕ) : 0< Q q := le_max_left 1 q
  choose g B u using fun q => cut D (v q)
  obtain ⟨t,z,d,y⟩ := roots h.two u
  obtain ⟨C,c,s⟩ := h.samples
  choose T l a b e using fun q => s _ _ _ (t q) (u q) (z q) (d q)
  refine ⟨C,T,c,?_,?_,fun q _ => e q,?_⟩
  · intro q r p w dr i
    have m : Q q∣Q r := by rw [eq q p,eq r w];exact dr
    have f := (l q).compatible (l r) h (u q) (u r) m (z q) (y q r (Nat.le_of_dvd w dr)) i
    rwa [eq q p] at f
  · intro q p
    simpa only [eq q p] using a q
  · intro q p
    refine ⟨g q,B q,t q,?_,z q,d q,l q,?_⟩
    · simpa only [eq q p] using u q
    · simpa only [eq q p] using b q

#print axioms Good.all

end ThreeCubesResearch.QuadLift
