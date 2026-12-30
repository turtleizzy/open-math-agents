import Dec30WTSupport

/-! Every nontrivial class surviving a block of common multiplier tests has large prime support. -/
namespace ThreeCubesResearch.WT

open Finset CubeDetect Monitor AP
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {M C ε : ℝ} {U T : Finset ℤ} {E W : ℤ → ℝ} {p k j : ℕ} {m : ℤ}

variable {i r s t a b : ℕ} {V : Finset (ℕ × ℕ)}

variable {f : ℕ → ℕ} {A B D G n : ℤ}

def Good (p : ℕ) (m : ℤ) := (m:ZMod p)≠0 ∧ Local p m

def Matches (f : ℕ → ℕ) (k t : ℕ) (A B : ℤ) := ∀ i : ℕ, i< t →
  ∃ u : ℤ, PellGrid.Cube (f (k+i+1)) (u*A) ∧ PellGrid.Cube (f (k+i+1)) (u*B)

theorem remove {r z : ℤ} (a : p.Prime) (e : m=r*z^3) (h : Good p m) : Local p r := by
  let : Fact p.Prime := ⟨a⟩
  obtain ⟨i,l⟩ := h
  rw [e,Int.cast_mul,Int.cast_pow] at i l
  exact Local.remove (right_ne_zero_of_mul i) ⟨z,rfl⟩ l

theorem Rapid.large (r : Rapid f) (v : Noncube m) (h : ∀ i, i< t → Good (f (k+i+1)) m) :
    3^t≤9*2^k*height (volume m) := by
  obtain ⟨b,z,u,e,l⟩ := reduce v
  refine r.bound u (fun i j => ?_) l
  exact remove (r.1.step _).1 e (h i j)

theorem base_nonzero (a : p.Prime) (h : PellGrid.Cube p (G*A)) : (A:ZMod p)≠0 := by
  let : Fact p.Prime := ⟨a⟩
  obtain ⟨b,z,i⟩ := h
  rw [Int.cast_mul] at i
  exact right_ne_zero_of_mul (i.trans_ne (pow_ne_zero _ z))

theorem Matches.good (r : Universal f) (h : Matches f k t A B)
    (i : ℕ) (j : i< t) : Good (f (k+i+1)) (A*B^2) := by
  have a := (r.step (k+i)).1
  let : Fact (f (k+i+1)).Prime := ⟨a⟩
  obtain ⟨u,l,y⟩ := h i j
  obtain ⟨b,e⟩ := common_cube a l y
  rw [Good,Int.cast_mul,Int.cast_pow]
  exact ⟨mul_ne_zero (base_nonzero a l) (pow_ne_zero _ (base_nonzero a y)),b,e⟩

theorem dichotomy (r : Rapid f) (b : B≠0) (h : Matches f k t A B) :
    NX.Toric.Trivial A B ∨ 3^t≤9*2^k*height (volume (A*B^2)) :=
  or_iff_not_imp_left.mpr fun v => r.large (untrivial v b) (h.good r.1)

#print axioms dichotomy
end

end ThreeCubesResearch.WT
