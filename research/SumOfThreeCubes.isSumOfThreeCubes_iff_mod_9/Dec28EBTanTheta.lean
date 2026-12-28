import Dec28EBTanDiv

/-! Cancelling a square in the cubic order by the differentiated norm equation. -/
namespace ThreeCubesResearch.FixedGrid

open NormGrid EisensteinResidual QuadraticAlgebra

variable {R : Type*} [CommRing R]

def hh (z d : R) : Vec R := ⟨-z,d,0⟩

def remainder (n a : R) (X Y D : Vec R) := diff (sc a Y) (mul n (adj n X) D)

theorem leading (n z d : R) :
    diff (adj n (hh z d)) (mul n (hh z d) ⟨2*z,d,0⟩)=axes (3*z^2) := by
  apply Vec.ext <;> simp only [hh,diff,adj,mul,axes] <;> ring

theorem derivative (n z d t h : R) :
    diff (axes (3*(n*d^2*h-z^2*t))) (mul n (adj n (hh z d)) (hh t h)) =
      mul n (hh z d) ⟨2*z*t,d*t+z*h,2*d*h⟩ := by
  apply Vec.ext <;> simp only [hh,diff,adj,mul,axes] <;> ring

theorem remainder_mul (n a : R) (X Y D : Vec R) :
    mul n X (remainder n a X Y D) = delta D (mul n X Y) a (N n X) := by
  rw [remainder,prod_diff,prod_sc,prod_adj];rfl

theorem remainder_adj (n a : R) (X Y D : Vec R) :
    mul n (remainder n a X Y D) (adj n Y) =
      diff (axes (a*N n Y)) (mul n (adj n (mul n X Y)) D) := by
  rw [remainder,NormGrid.mul_comm,prod_diff,prod_sc,NormGrid.mul_comm n (adj n Y) Y,
    adj_pair,adj_prod,←prod_assoc,NormGrid.mul_comm n (adj n Y) (adj n X)]
  rw [show sc a (axes (N n Y))=axes (a*N n Y) by apply Vec.ext <;> simp [sc,axes]]

variable {n a z d t h : R} {X Y U : Vec R}

theorem remainder_divides (w : mul n X Y=hh z d)
    (j : N n X ∣ a*N n Y-3*(n*d^2*h-z^2*t)) :
    Divides n X (mul n (remainder n a X Y (hh t h)) (adj n Y)) := by
  rw [remainder_adj,w]
  let b := 3*(n*d^2*h-z^2*t)
  have e : Divides n X (axes (a*N n Y-b)) := by
    obtain ⟨k,g⟩ := j
    refine ⟨sc k (adj n X),?_⟩
    rw [prod_sc,adj_pair]
    change a*N n Y-b=_ at g
    rw [g]
    apply Vec.ext <;> simp [sc,axes,_root_.mul_comm]
  have f : Divides n X (diff (axes b) (mul n (adj n (hh z d)) (hh t h))) := by
    unfold b
    rw [derivative,←w,prod_assoc]
    exact ⟨_,rfl⟩
  have r (c : R) (V : Vec R) :
      diff (axes c) V=plus (axes (c-b)) (diff (axes b) V) := by
    apply Vec.ext <;> simp only [axes,diff,plus] <;> ring
  rw [r]
  exact e.add f

theorem third_mem (w : mul n X Y=hh z d)
    (j : Divides n X (mul n U (adj n Y))) :
    3*z^2 ∈ annihilator n X U := by
  change Divides n X (sc (3*z^2) U)
  rw [←mul_axes,←leading n z d,←w,prod_diff]
  apply (sharp_mem j).sub
  rw [NormGrid.mul_comm,prod_assoc,prod_assoc]
  exact ⟨_,rfl⟩

theorem lift_member (w : mul n X Y=hh z d) {s : R}
    (j : s ∈ annihilator n X (remainder n a X Y (hh t h))) :
    ∃ T, mul n (mul n X X) T = sc s (delta (hh t h) (hh z d) a (N n X)) := by
  obtain ⟨T,g⟩ := j
  exact ⟨T,by rw [prod_assoc,g,prod_sc,remainder_mul,w]⟩

#print axioms third_mem
#print axioms remainder_divides
#print axioms lift_member

end ThreeCubesResearch.FixedGrid
