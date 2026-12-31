import Dec30VTNRow
import Dec30VTRecover
import Dec30NXHGrid

/-! Exact versus local lifting on the quartic family, and the two signed grids. -/
namespace ThreeCubesResearch.VT.Quart

open NX.Toric

set_option maxHeartbeats 2100000

variable (j : ℤ)

theorem lift (h : 0≤j) : Trivial (A j) 1 ↔ Cube (Z j) := by
  constructor
  · intro q
    obtain ⟨_,_,z,_,_,g⟩ := (row j).ratio (mixed j h).dn (primitive j) q
    exact exact_root g (by unfold U;positivity)
  rintro ⟨t,r⟩
  refine ⟨(↑(V*t^2) : ℚ),?_⟩
  unfold A
  rw [r]
  push_cast
  ring

theorem solve (h : 0≤j) (q : Cube (Z j)) :
    ∃ x y z : ℤ, x^3+y^3+z^3=level j :=
  (row j).solve (mixed j h).dn (primitive j) ((lift j h).mpr q)

theorem extra {m : ℤ} (h : 0≤j) (q : Local m (Z j)) : Full m (A j) 1 (C j) (D j) := by
  obtain ⟨l,o,r⟩ := (row j).nz (mixed j h).dn
  exact ⟨⟨l,by unfold A;rw [sq];exact (q.mul q).scale V⟩,
    ⟨o,by simpa using Local.exact_cube 1 m⟩,
    r,by unfold C;rw [mul_comm (Z j)];exact q.scale _⟩

theorem grid (h : 0≤j) {n : ℤ} (s : n=level j ∨ n= -level j) :
    Grid n (Full (3*n)) ∧ ∀ bad : Finset ℚ,
      Grid n (fun a b c d => Full (3*n) a b c d ∧ Free bad a c) := by
  have u := full j h
  rw [←scale_one] at u ⊢
  rcases s with rfl | rfl
  · exact local_grid_of (pos j h).ne' (mixed j h) u
  exact local_grid_of (neg_ne_zero.mpr (pos j h).ne') (mixed j h).minus
    (by rw [mul_neg];exact u.minus)

theorem fourth (h : 0≤j) : Z j^4<level j := by
  rw [←sub_pos]
  unfold level A C V U Z
  ring_nf
  positivity

#print axioms lift
#print axioms solve
#print axioms grid
#print axioms fourth

end ThreeCubesResearch.VT.Quart
