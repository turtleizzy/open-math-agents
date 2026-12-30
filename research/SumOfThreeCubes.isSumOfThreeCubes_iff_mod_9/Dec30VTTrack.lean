import Dec30VTPage

/-! One sequence of test primes. Each block has its own finite horizon. -/
namespace ThreeCubesResearch.VT.Log

open Polynomial Finset AP CubeDetect WT Monitor
open scoped Classical

set_option maxHeartbeats 2100000

noncomputable section

variable {f : ℕ → ℕ} {m : ℤ} {j k t : ℕ}

def horizon (j : ℕ) := 3^(3^(start j):ℕ)

theorem ready {R : ℕ} (v : digits (digits R)≤ start j) : R≤horizon j := by
  have y : digits R≤3^(start j) := le_trans
    (Nat.lt_pow_succ_log_self (by decide : 1<3) _).le (Nat.pow_le_pow_right (by decide) v)
  exact le_trans (Nat.lt_pow_succ_log_self (by decide : 1<3) _).le
    (Nat.pow_le_pow_right (by decide) y)

def partAt (j i : ℕ) := residue dictionary (primes (horizon j)) (place j) i

theorem part_mark (j i : ℕ) : Mark (partAt j i) := residue_mark _ _ _ _

def records (j i r : ℕ) := ∀ x∈candidates (horizon j), Local r x ↔ partAt j i x=0

def Track (f : ℕ → ℕ) := ∀ i : ℕ, Strong (f i) (f (i+1)) ∧
  records (page i) (i-start (page i)) (f (i+1))

theorem construct (B : ℕ) : ∃ f : ℕ → ℕ, f 0=B ∧ Track f := by
  have r (i a : ℕ) : ∃ p, Strong a p ∧ records (page i) (i-start (page i)) p := by
    obtain ⟨p,s,u⟩ := realize (part_mark (page i) (i-start (page i)))
      (show 0∉candidates (horizon (page i)) from notMem_erase _ _) a
    exact ⟨p,s,fun x l => (u x l).2⟩
  choose g y using r
  let f : ℕ → ℕ := Nat.rec (motive:=fun _ => ℕ) B (fun i a => g i a)
  exact ⟨f,rfl,fun i => y i (f i)⟩

theorem step_read (r : Track f) {i : ℕ} (w : i<width j) (z : Noncube m)
    (v : volume m≤horizon j) (h : Good (f (start j+i+1)) m) : partAt j i m=0 := by
  obtain ⟨a,u⟩ := r (start j+i)
  rw [belongs w,Nat.add_sub_cancel_left] at u
  obtain ⟨x,d,e,b,t₀⟩ := WT.reduce z
  have l : d≠0 := by intro y;exact z.ne (by simp [b,y])
  have q := (u x (representative e t₀ v)).mp (WT.remove a.1 b h)
  rw [b,part_mark j i _ _ e.ne (pow_ne_zero 3 l),q,(part_mark j i).cube l,zero_add]

def Quiet (f : ℕ → ℕ) (m : ℤ) (k t : ℕ) :=
  ∀ i : ℕ, i<t → Good (f (k+i+1)) m

theorem complete (r : Track f) (z : Noncube m) (h : Quiet f m k t)
    (v : digits (digits (volume m))≤ start j)
    (i : k≤ start j) (l : start (j+1)≤k+t) :
    place j^3∣num dictionary (WT.support m) m := by
  have y := ready v
  refine receives (covered y) (positive j) (clean j)
    (fun p e => different j (mem_filter.mp e).2) (fun a w => step_read r w z y ?_)
  rw [advance] at l
  change a<width j at w
  have q := h (start j+a-k) (by omega)
  rwa [Nat.add_sub_of_le (by omega : k≤ start j+a)] at q

#print axioms construct
#print axioms step_read
#print axioms complete

end

end ThreeCubesResearch.VT.Log
