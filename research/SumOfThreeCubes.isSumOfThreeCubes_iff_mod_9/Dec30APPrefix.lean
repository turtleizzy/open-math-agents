import Dec30APWeighted

/-! An initial block of k testing primes for any list of fewer than (3^(k+1)−1)/2 noncube integers. -/
namespace ThreeCubesResearch.AP

open Finset Filter Topology
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {A B D : ℕ → Prop} {s w u : ℝ}

open CubeDetect
variable {L p q : ℕ} {m : ℤ} {S : Finset ℕ}

variable {u' : ℤ} {T : List ℤ}

variable {f g : ℤ → ZMod 3} {x y : ℤ}

open Monitor
variable {U : Finset ℤ} {H R : ℕ}

variable {W : ℤ → ℝ}

theorem at_start (B : ℕ) : ∃ f : ℕ → ℕ, f 0=B ∧ Universal f := by
  choose g u using Monitor.extend
  let E := Equiv.intEquivNat
  let m (k : ℕ) := E.symm (Nat.unpair k).1
  let f : ℕ → ℕ := Nat.rec (motive:=fun _ => ℕ) B (fun k a => g a (m k))
  have a (k : ℕ) : Strong (f k) (f (k+1)) := (u (f k) (m k)).1
  refine ⟨f,rfl,strictMono_nat_of_lt_succ fun k => (a k).2.1,a,?_⟩
  intro z h k
  let j := Nat.pair (E z) k
  have e : m j=z := by simp [m,j]
  refine ⟨j,Nat.right_le_pair _ _,?_⟩
  have t : Noncube (m j) := e.symm ▸ h
  intro y
  rw [←e]
  exact (u (f j) (m j)).2 t y

theorem prepend {f : ℕ → ℕ} (r : Universal f) (h : Strong H (f 0)) :
    ∃ g : ℕ → ℕ, g 0=H ∧ Universal g ∧ ∀ j, g (j+1)=f j := by
  let g : ℕ → ℕ := fun j => Nat.casesOn j H f
  have s (j : ℕ) : Strong (g j) (g (j+1)) := by
    cases j
    · exact h
    exact r.step _
  refine ⟨g,rfl,⟨strictMono_nat_of_lt_succ fun j => (s j).2.1,s,?_⟩,fun _ => rfl⟩
  intro m v k
  obtain ⟨j,u,t⟩ := r.tests m v k
  exact ⟨j+1,by omega,t⟩

theorem prefix_test (v : ∀ x ∈ U, Noncube x) (H k : ℕ) (i : 2*U.card+1<3^(k+1)) :
    ∃ f : ℕ → ℕ, f 0=H ∧ Universal f ∧ ∀ x ∈ U, ∃ j : ℕ, j< k ∧ ¬Local (f (j+1)) x := by
  induction k generalizing H U with
  | zero =>
    have e : U=∅ := card_eq_zero.mp (by norm_num at i; omega)
    obtain ⟨f,t,r⟩ := at_start H
    exact ⟨f,t,r,by simp [e]⟩
  | succ k ih =>
    by_cases z : U.Nonempty
    · obtain ⟨p,a,b⟩ := third v z H
      let V := U.filter (fun x : ℤ => Local p x)
      have h : 2*V.card+1<3^(k+1) := by
        rw [pow_succ (3:ℕ) (k+1)] at i
        change 3*V.card< U.card at b
        omega
      obtain ⟨f,t,r,l⟩ := ih (U:=V) (fun x u => v x (mem_filter.mp u).1) p h
      obtain ⟨g,q,d,y⟩ := prepend r (t.symm ▸ a)
      refine ⟨g,q,d,?_⟩
      intro x j
      by_cases m : Local p x
      · obtain ⟨w,u,o⟩ := l x (mem_filter.mpr ⟨j,m⟩)
        exact ⟨w+1,by omega,by rw [y]; exact o⟩
      exact ⟨0,by omega,by rw [y,t]; exact m⟩
    obtain ⟨f,t,r⟩ := at_start H
    exact ⟨f,t,r,by simp [not_nonempty_iff_eq_empty.mp z]⟩

#print axioms prefix_test
end

end ThreeCubesResearch.AP
