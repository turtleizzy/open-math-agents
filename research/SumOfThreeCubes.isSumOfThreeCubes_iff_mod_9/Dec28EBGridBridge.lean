import Dec28EBGridTheorem
import Dec26GridLift

namespace ThreeCubesResearch.FixedGrid

open NormGrid EisensteinResidual QuadraticAlgebra

/-- On the integral order the fixed scalar system is the grid
with rational twist m and first cubic factor divisible by m. -/
theorem bridge {n m x y z : ℤ} {A : Vec ℤ} {B : Vec Eis} (j : m ≠ 0) :
    Lift n m A B x y z ↔ NormGrid.Lift n (m:Eis) (sc m A) B (pair x y) z := by
  have cn : (n:Eis)=put n := by ext <;> simp [put]
  have cm : (m:Eis)*pair x y=⟨m*x,m*y⟩ := by ext <;> simp [pair]
  have nm : (m:Eis).norm=m*m := by rw [norm_formula];simp [sq]
  have rr : NormGrid.R n B=factor n B := rfl
  constructor
  · intro h
    refine ⟨by exact_mod_cast j,?_,?_,?_⟩
    · rw [cn,cm];exact h.col
    · rw [mul_sc,rr,h.row,double_sc,nm]
    rw [norm_sc,h.balance,nm]
    simp only [pair]
    ring
  intro h
  constructor
  · apply sc_inj j
    rw [double_sc,←rr,←mul_sc,h.row,nm]
  · rw [←cn,←cm];exact h.col
  apply mul_left_cancel₀ (pow_ne_zero 3 j)
  rw [←norm_sc,h.balance,nm]
  simp only [pair]
  ring

#print axioms bridge

end ThreeCubesResearch.FixedGrid
