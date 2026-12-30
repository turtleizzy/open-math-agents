import Dec30VTThirteen

/-! Every odd prime divisor of a successful exponent forces a cube in one of two coprime factors. -/
namespace ThreeCubesResearch.VT.Odd

open Pell.Solution₁
set_option maxHeartbeats 2000000

variable {d b : ℤ} (e : Pell.Solution₁ d)

def U : ℕ → ℤ
  | 0 => 0
  | n+1 => (e^n).x+e.x*U n

def F (n : ℕ) (s : ℤ) := U e (n+1)+s*U e n

theorem y (n : ℕ) : (e^n).y=e.y*U e n := by
  induction n with
  | zero => simp [U]
  | succ n h => rw [pow_succ,y_mul,h,U];ring

theorem relation (n : ℕ) : U e (n+1)^2-2*e.x*U e (n+1)*U e n+(U e n)^2=1 := by
  have t := (e^n).prop
  rw [y e n] at t
  rw [U]
  linear_combination t-(U e n)^2*e.prop

theorem coprime (n : ℕ) : IsCoprime (F e n (-1)) (F e n 1) := by
  refine ⟨F e n (-1)-(1-e.x)*U e (n+1),(1-e.x)*U e (n+1),?_⟩
  unfold F
  linear_combination relation e n

theorem factor (n : ℕ) (v : e.y≠0) :
    (e^(2*n+1)).y=e.y*F e n (-1)*F e n 1 := by
  apply mul_right_cancel₀ v
  rw [Thirteen.odd_y,y e (n+1),y e n]
  unfold F
  ring

theorem coefficient (n : ℕ) :
    d*e.y ∣ (e^n).x*e.x*U e n-(n:ℤ) := by
  induction n with
  | zero => simp [U]
  | succ n h =>
    obtain ⟨j,a⟩ := h
    have t := (e^n).prop
    rw [y e n] at t
    rw [pow_succ,x_mul,U,Nat.cast_succ,y e n]
    refine ⟨j+(e^n).x*e.y*U e (n+1)+e.y*U e n^2+e.y*U e n*e.x*U e (n+1),?_⟩
    rw [U]
    linear_combination a+t+(e^n).x*((e^n).x+e.x*U e n)*e.prop

theorem remainder (n : ℕ) :
    d*e.y ∣ F e n (-1)*F e n 1-((2*n+1:ℕ):ℤ) := by
  obtain ⟨j,a⟩ := coefficient e n
  refine ⟨2*j+2*e.y*U e n^2,?_⟩
  have t := (e^n).prop
  rw [y e n] at t
  unfold F
  rw [U]
  push_cast
  linear_combination 2*a+t+(U e n)^2*e.prop

theorem needed (db : b∣d) (n : ℕ) (v : e.y≠0) (p : Nat.Prime (2*n+1))
    (c : Cube (b^2*(e^(2*n+1)).y)) :
    Cube (F e n (-1)) ∨ Cube (F e n 1) := by
  rw [factor e n v] at c
  have a : Prime (((2*n+1:ℕ)):ℤ) := Int.prime_iff_natAbs_prime.mpr (by rw [Int.natAbs_natCast];exact p)
  exact Thirteen.split a (coprime e n) ((mul_dvd_mul db (dvd_refl e.y)).trans
    (remainder e n)) c

#print axioms needed

end ThreeCubesResearch.VT.Odd
