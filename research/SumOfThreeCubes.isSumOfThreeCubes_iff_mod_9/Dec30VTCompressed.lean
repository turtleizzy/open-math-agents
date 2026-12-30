import Dec30VTSlot

/-! Simultaneous tests using only two marks per three degrees of the support polynomials. -/
namespace ThreeCubesResearch.VT.Log

open Polynomial Finset AP CubeDetect WT Monitor
open scoped Classical

set_option maxHeartbeats 2000000

noncomputable section

variable {S : Finset ℕ} {m : ℤ} {p H t : ℕ} {U : Finset ℤ}

theorem series (M : ℕ → ℤ → ZMod 3) (r : ∀ i, Mark (M i)) (z : 0∉U) (B t : ℕ) :
    ∃ f : ℕ → ℕ, f 0=B ∧ Universal f ∧
      ∀ (i : ℕ), i<t → ∀ m∈U, Local (f (i+1)) m ↔ M i m=0 := by
  induction t generalizing B M with
  | zero =>
    obtain ⟨f,e,y⟩ := at_start B
    exact ⟨f,e,y,by simp⟩
  | succ t ih =>
    obtain ⟨p,k,w⟩ := realize (r 0) z B
    obtain ⟨g,e,y,u⟩ := ih (fun i => M (i+1)) (fun i => r _) p
    obtain ⟨f,l,v,q⟩ := prepend y (e.symm ▸ k)
    refine ⟨f,l,v,?_⟩
    intro i a m b
    rw [q]
    cases i with
    | zero => rw [e];exact (w m b).2
    | succ i => exact u i (by omega) _ b

def candidates (H : ℕ) := (Icc (-((H:ℤ)^2)) ((H:ℤ)^2)).erase (0:ℤ)

theorem representative {x : ℤ} (v : Noncube x) (q : Pair x (volume m))
    (h : volume m≤H) : x∈candidates H := by
  obtain ⟨a,b,e,y⟩ := q
  have l : x.natAbs≤H^2 := by
    calc
      _ = a*b^2 := e
      _ ≤ (a*b)^2 := by rw [mul_pow];gcongr;exact Nat.le_self_pow (by decide) _
      _ ≤ _ := by rw [y];gcongr
  have w : |x| ≤ (H:ℤ)^2 := by
    rw [←Int.natCast_natAbs]
    exact_mod_cast l
  exact mem_erase.mpr ⟨v.ne,mem_Icc.mpr (abs_le.mp w)⟩

def primes (H : ℕ) := (Icc 1 H).filter Nat.Prime

theorem covered (h : volume m≤H) : WT.support m ⊆ primes H := by
  intro p a
  have v : p.Prime := Nat.prime_of_mem_primeFactors (mem_filter.mp a).1
  have d : p∣volume m := dvd_prod_of_mem (fun p => p) a
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨v.pos,(Nat.le_of_dvd (volume_pos _) d).trans h⟩,v⟩

theorem detect {P : ℕ → Poly} (v : Coding P (primes H)) (B t : ℕ) :
    ∃ f : ℕ → ℕ, f 0=B ∧ Universal f ∧
      ∀ m : ℤ, Noncube m → volume m≤H → 2*cost P (WT.support m)≤3*t →
        ∃ j : ℕ, j<t ∧ ¬WT.Good (f (j+1)) m := by
  let S := primes H
  let M := fun j m => (num P S m).coeff (slot j)
  have z : 0∉candidates H := notMem_erase _ _
  have r : ∀ j, Mark (M j) := fun j => mark P S _
  obtain ⟨f,y,k,w⟩ := series M r z B t
  refine ⟨f,y,k,?_⟩
  intro m q h e
  obtain ⟨j,b,l⟩ := compressed P v q (covered h)
  have i : j<t := by omega
  obtain ⟨x,d,u,a,t₀⟩ := WT.reduce q
  refine ⟨j,i,?_⟩
  intro g
  have z₁ : d≠0 := by intro v; exact q.ne (by simp [a,v])
  have m₀ := (w j i x (representative u t₀ h)).mp (WT.remove (k.step j).1 a g)
  apply l
  change M j m=0
  rw [a,r j _ _ u.ne (pow_ne_zero 3 z₁),m₀,(r j).cube z₁,zero_add]

#print axioms series
#print axioms detect

end

end ThreeCubesResearch.VT.Log
