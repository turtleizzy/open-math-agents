import Dec30LGTransport

/-! An even row reduces to a row at one eighth the level by dividing representatives at four times the modulus. -/
namespace ThreeCubesResearch.LG

open Stride FX.Mesh DyadicCount
open scoped Classical
set_option maxHeartbeats 900000

noncomputable section

variable {n C K r : ℤ} {b q d t m s j k h Y L : ℕ}
  {U V W X Z : Vec} {T : ℕ → Vec}


open Finset
variable {N : Vec} {a c u v H B R : ℤ} {i : Fin 3}

variable {f g l z o J M D P : ℕ} {A E F G : Vec} {x y w : ℤ}

variable {C₀ : ℤ} {R₀ W₀ V₀ : ℕ}

variable {P₀ : Vec} {d₀ q₀ B₀ m₀ : ℤ}


variable {F₀ : ℕ → Vec}


def HalfRow (T F₀ : ℕ → Vec) := ∀ q : ℕ, 0 < q → T (q*4) = (2:ℤ) • F₀ q

theorem half_row (s : Row n T) (o : ¬HasOdd (T 2)) :
    ∃ F₀, HalfRow T F₀ := by
  refine ⟨fun q i => T (q*4) i / 2,fun q p => ?_⟩
  ext i
  have d : 2 ∣ q*4 := dvd_mul_of_dvd_right (by decide) _
  have y := s.compatible _ _ (by decide : 0 < 2) (by positivity) d i
  have r : (2:ℤ) ∣ T 2 i := by by_contra u;exact o ⟨i,u⟩
  simp only [Pi.smul_apply,smul_eq_mul]
  omega

theorem HalfRow.descend (a : HalfRow T F₀) (s : Row n T) :
    ∃ z : ℤ, n=8*z ∧ Row z F₀ := by
  have e (q : ℕ) (p : 0 < q) : (8:ℤ)*(q:ℤ)^2 ∣ 8*cube (F₀ q)-n := by
    have y := s.precise (q*4) (by positivity)
    rw [a q p,Stride.cube_scale,Nat.cast_mul] at y
    norm_num at y
    exact dvd_trans ⟨2,by ring⟩ y
  have d := e 1 (by decide)
  norm_num at d
  have h : (8:ℤ) ∣ n := by simpa using dvd_sub (dvd_mul_right 8 (cube (F₀ 1))) d
  obtain ⟨z,r⟩ := h
  refine ⟨z,r,fun q t p u v i => ?_,fun q p => ?_⟩
  · have y := s.compatible (q*4) (t*4) (by positivity) (by positivity) (mul_dvd_mul_right v 4) i
    rw [a q p,a t u,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,Nat.cast_mul] at y
    apply (mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0)).mp
    rw [mul_sub]
    exact dvd_trans ⟨2,by norm_num;ring⟩ y
  have f := e q p
  rw [r,←mul_sub] at f
  exact (mul_dvd_mul_iff_left (by decide : (8:ℤ) ≠ 0)).mp f

theorem HalfRow.size (a : HalfRow T F₀) (p : 0 < q) : sz (T (q*4))=2*sz (F₀ q) := by
  rw [a q p,sc_sz,abs_of_pos (by decide : (0:ℤ) < 2)]

#print axioms HalfRow.descend

end
end ThreeCubesResearch.LG
