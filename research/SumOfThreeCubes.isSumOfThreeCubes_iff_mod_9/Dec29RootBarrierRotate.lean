import Dec29RootBarrierMain

/-! Rotating the coordinate that is a unit at the bad prime. No condition on the initial progression step relative to the prime is necessary. -/
namespace ThreeCubesResearch.RootBarrier

open Stride FX.Mesh Seven Block

variable {n D : ℤ} {A : Vec} {E p : ℕ} {T : ℕ → Vec}

def turn (i : Fin 3) (X : Vec) : Vec := fun j => X (i+j)

theorem turn_cube (i : Fin 3) (X : Vec) : cube (turn i X)=cube X := by
  fin_cases i
  · rfl
  · change X 1^3+X 2^3+X 0^3=_; unfold cube; ring
  · change X 2^3+X 0^3+X 1^3=_; unfold cube; ring

theorem turn_le (i : Fin 3) (X : Vec) : sz (turn i X)≤ sz X := bound (fun j => coord X (i+j))

theorem Fixed.turn (f : Fixed n D A E T) (i : Fin 3) (p : ℕ) (s : 0< p) :
    Fixed n D (RootBarrier.turn i A) (E*p) (fun q => RootBarrier.turn i (T q)) := by
  refine ⟨⟨fun q r h u g j => f.row.compatible _ _ h u g (i+j),fun q h => ?_⟩,
    (turn_cube i A).trans f.level,Nat.mul_pos f.pos s,fun r j => ?_⟩
  · rw [turn_cube]; exact f.row.precise q h
  · rw [mul_assoc]
    exact f.close (p*r) (i+j)

theorem no_zero (f : Fixed n D A E T) (hn : ∀ y : ℤ, y^3≠n) (d : D≠0) :
    coeff A 0 ≠ 0 := by
  have a : n≠0 := by simpa [eq_comm] using hn 0
  have q (t : ℤ) : cube A - t^3 ≠0 := by
    intro e
    rw [f.level,sub_eq_zero] at e
    have k : D^3∣t^3 := e ▸ dvd_mul_left _ _
    obtain ⟨b,rfl⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : (3:ℕ)≠0)).mp k
    apply hn b
    apply mul_left_cancel₀ (pow_ne_zero 3 d)
    linear_combination -e
  exact mul_ne_zero (mul_ne_zero (by rw [f.level];exact mul_ne_zero a (pow_ne_zero 3 d)) (q _)) (q _)

#print axioms Fixed.turn
#print axioms no_zero

end ThreeCubesResearch.RootBarrier
