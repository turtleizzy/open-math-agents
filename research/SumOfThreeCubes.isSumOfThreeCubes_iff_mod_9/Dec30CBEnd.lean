import Dec30CBLimit

/-! No rational slope can satisfy the equations at infinity when the second linear form vanishes. -/

namespace ThreeCubesResearch.Bridge

open NX.Toric

set_option maxHeartbeats 2500000

theorem nowhere (r : ℚ) : r^3≠2 ∧ r^3≠50 := by
  have inc : StrictMono (fun i : ℤ => i^3) := (show Odd 3 from ⟨1,rfl⟩).strictMono_pow
  have ng (m k : ℤ) (h : m^3<k) (j : k<(m+1)^3) : r^3 ≠ (k:ℚ) := by
    intro e
    have q : r.num^3=k := by
      simpa only [Rat.num_pow,Rat.num_intCast] using congrArg Rat.num e
    have s : m<r.num := inc.lt_iff_lt.mp (show m^3<r.num^3 by omega)
    have t : r.num < m+1 := inc.lt_iff_lt.mp (show r.num^3<(m+1)^3 by omega)
    omega
  constructor
  · simpa using ng 1 2 (by decide) (by decide)
  simpa using ng 3 50 (by decide) (by decide)

theorem slopes {s : ℚ} (sn : s≠0) : 2*s^3≠ -1 ∧ 50*s^3≠ -1 := by
  have t := nowhere (-1/s)
  constructor
  · intro h
    apply t.1
    field_simp
    linear_combination -h
  intro h
  apply t.2
  field_simp
  linear_combination -h

theorem endpt {s : ℚ} (sn : s≠0) {δ h w : ℝ}
    (hδ : δ^2=1-4*(s:ℝ)^3) (i : h^3+3*h*w^2+1-δ^2=0)
    (j : 3*(-1-h)^2+(3*w+δ)^2=4*δ^2) (k : 3*w+δ=0) : False := by
  rw [k] at j
  have e : (h-1)*(h+1)*(5*h-1)=0 := by
    linear_combination 4*i-4*h*(3*w-δ)*k/3+(h-3)*j/3
  rcases mul_eq_zero.mp e with t|t
  · rcases mul_eq_zero.mp t with f|f
    · have z : h=1 := by linarith
      rw [z] at j
      have q : 2*(s:ℝ)^3= -1 := by linarith
      exact (slopes sn).1 (by exact_mod_cast q)
    have z : h= -1 := by linarith
    rw [z] at j
    have q : 1-4*(s:ℝ)^3=0 := by linarith
    exact nonsquare_rat (y:=0) sn (by simpa using
      (show 1-4*s^3=0 by exact_mod_cast q).symm)
  have z : h=1/5 := by linarith
  rw [z] at j
  have q : 50*(s:ℝ)^3= -1 := by linarith
  exact (slopes sn).2 (by exact_mod_cast q)

#print axioms slopes
#print axioms endpt

end ThreeCubesResearch.Bridge
