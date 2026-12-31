import Dec30HABandExceptions

/-! A finite list with a common pole cannot achieve the relaxed best-hit bound if each row admits subquadratic hits along the required progressions. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

namespace Band

open LC SumOfThreeCubes
variable {p M Q : ℕ} {X Y V W U : Vec} {l : Fin 3} {z t x y : ℤ}
open Port
variable {R G N H s u h : ℕ} {w z' : ℤ}

variable {P : ℕ → ℕ → Vec} {F : ℕ → Vec → ℤ}


theorem excludes (y : Centered n M p m P) (nc : ∀ z : ℤ, z^3 ≠ n)
    (pr : p.Prime) (mp : 0 < M) (s : 0 < m) (v : ∀ i < m, Gentle n M p (P i))
    (cov : Covers n P m (Torus.scale m)) : False := by
  obtain ⟨C,_,w⟩ := cov
  obtain ⟨L,e⟩ := scarce y nc pr mp s v 2 (by decide)
  let R := Torus.scale m
  let j := L+4+2^(3*R+2)*C
  let N := p^j
  have l : j < N := (Nat.lt_two_pow_self (n:=j)).trans_le (Nat.pow_le_pow_left pr.two_le _)
  obtain ⟨q,b,d,S,t,a⟩ := e N ⟨j,rfl⟩ (by omega)
  obtain ⟨E,t',f⟩ := w (N^(3*R+1))
  exact incompatible (R:=R) (a:=C) (N:=N) (by have := Torus.scale_min m;omega)
    (by omega) (by omega) b d t a t' f

def Mild (n : ℤ) (T : ℕ → Vec) :=
  ∀ B M : ℕ, 0 < B → 0 < M → ∀ C : ℤ, 0 < C →
    ∃ t : ℕ, ∃ X, Hit n T ((1+M*t)*B) X ∧ C*(1+sz X) < (((1+M*t)*B:ℕ):ℤ)^2

theorem Mild.gentle (v : Mild n T) (mp : 0 < M) (pr : p.Prime) : Gentle n M p T := by
  rintro B ⟨j,rfl⟩ C cp
  have bp : 0 < (p^j:ℕ) := Nat.pow_pos pr.pos
  obtain ⟨t,X,f,e⟩ := v _ _ bp mp (C*((p^j:ℕ):ℤ)^2) (by positivity)
  refine ⟨1+M*t,by omega,?_,X,f,?_⟩
  · simp [Nat.coprime_add_mul_left_right]
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ ((p^j:ℕ):ℤ)^2)
  rw [Nat.cast_mul,mul_pow] at e
  rw [mul_right_comm C] at e
  exact e

#print axioms excludes
#print axioms Mild.gentle

end Band

end
end ThreeCubesResearch.HA
