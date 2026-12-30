import Dec30NXCommonDuplicate

/-! A sufficient sparsity condition for finite families with arbitrary shared prime factors. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Common

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {U : ι → Eis} {n m : ℤ}

def Sparse (n : ℤ) (U : ι → Eis) : Prop :=
  ∀ p : ℕ, [Fact p.Prime] → (∀ i, IsCoprime (U i).norm (p:ℤ)) →
    (∀ i, EqE ((p:ℤ)^12) 1 (U i)) ∨
    4<p ∧ IsCoprime n (p:ℤ) ∧ ∃ r : ℕ, (shifts U p).card≤r ∧ Step.cutoff r (3*r)<p

def Rows (n m : ℤ) (h : ι → ℤ) : Prop :=
  ∀ L : ℤ, ∃ z : ℤ, L < |z| ∧
    ∀ i, ∃ X : Eis, (1:ℤ) ≡ mark X [ZMOD m] ∧ z^3+(h i)^3*X.norm=n

theorem finite_model (ad : Positive n) (c : ∀ i, Clean n (U i)) (s : Sparse n U)
    (p : ℕ) [hp : Fact p.Prime] (k : ℕ) (w : k≠0) :
    Model n ((p:ℤ)^k) (fun u => (twice U u)^3) (fun _ => 1) := by
  by_cases t : ∀ i, ¬(p:ℤ)∣(U i).norm
  · have l (i : ι) := ((Nat.prime_iff_prime_int.mp hp.out).coprime_iff_not_dvd.mpr (t i)).symm
    rcases s p l with a|⟨q,g,r,f,b⟩
    · exact base ad (fun i => by simpa [twice] using (a i.1).pow 3) (fun _ => Int.ModEq.refl _)
    rw [←shifts_twice] at f
    exact ordinary_cube (U:=twice U) q g w (fun i => l i.1) f b
  push Not at t
  obtain ⟨j,i⟩ := t
  exact doubled c w j i

theorem finite_rows (ad : Positive n) (nz : n≠0) (c : ∀ i, Clean n (U i)) (s : Sparse n U)
    (hm : m≠0) : Rows n m (fun i => (U i).norm) := by
  have t : Clean n (whole (fun i => twice U i^3)) :=
    Clean.prod _ (fun i => (c i.1).pow _)
  intro L
  obtain ⟨z,w,_,h⟩ := from_models nz hm t.1.ne' (finite_model ad c s) L
  refine ⟨z,w,fun i => ?_⟩
  simpa [twice] using h (i,true)

#print axioms finite_rows

end Common

end ThreeCubesResearch.NX
