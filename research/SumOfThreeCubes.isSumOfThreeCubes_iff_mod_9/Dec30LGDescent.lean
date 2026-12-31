import Dec30LGFour

/-! Savings and the deep initial vector descend to the half row, and every recovered charge lifts back. -/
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


theorem HalfRow.reads (a : HalfRow T F₀) (s : Row n T) (p : 0 < q)
    (v : Reads F₀ q V Y) : Reads T (q*4) ((4:ℤ) • V) Y := by
  intro h u l
  have f := dot_change s ((4:ℤ) • V) (dvd_mul_right h 4) (by positivity)
  rw [show dot ((4:ℤ) • V) (T (q*4))-dot ((4:ℤ) • V) (T h) =
    8*(dot V (F₀ q)-dot V (F₀ h)) +
    (dot ((4:ℤ) • V) (T (h*4))-dot ((4:ℤ) • V) (T h)) by
      rw [a q p,a h u]
      simp [dot]
      ring]
  exact dvd_add (dvd_mul_of_dvd_right (v h u l) _) f

theorem HalfRow.lift (a : HalfRow T F₀) (s : Row n T) (p : 0 < b)
    (v : Output F₀ b Y M) (l : M*4 ≤ L) : Output T b Y L := by
  obtain ⟨t,z,e,V,w,r⟩ := v
  refine ⟨t*4,by positivity,(Nat.mul_le_mul_right 4 e).trans l,(4:ℤ) • V,?_⟩
  rw [←mul_assoc]
  exact ⟨a.least (mul_pos p z) w,a.reads s (mul_pos p z) r⟩

theorem HalfRow.saving (a : HalfRow T F₀) (p : 0 < q)
    (e : Saving C T (q*4)) (d : 2*K ≤ C) : Saving K F₀ q := by
  obtain ⟨W,w,r⟩ := e.weaken d
  obtain ⟨V,rfl,v⟩ := a.split p w
  refine ⟨V,v,?_⟩
  rw [sc_sz,abs_of_pos (by decide : (0:ℤ) < 4),a.size p,Nat.cast_mul,Nat.cast_ofNat] at r
  linarith only [r]

theorem HalfRow.range (a : HalfRow T F₀) (p : 0 < b) (e : Range C T b L)
    (d : 2*K ≤ C) (l : M*4 ≤ L) : Range K F₀ b M := by
  intro m u w
  apply a.saving (mul_pos p u) _ d
  rw [mul_assoc]
  exact e _ (by positivity) ((Nat.mul_le_mul_right 4 w).trans l)

theorem HalfRow.deep (a : HalfRow T F₀) (s : Row n T) (p : 0 < b) (e : Deep T b Y) :
    Deep F₀ b Y := by
  obtain ⟨V,v,r⟩ := e
  have w : On T (b*4) ((4:ℤ) • V) := by
    simpa using v.up s p (by decide : 0 < (4:ℕ))
  exact ⟨V,(a.iff p).mp w,r⟩

#print axioms HalfRow.lift
#print axioms HalfRow.range
#print axioms HalfRow.deep

end
end ThreeCubesResearch.LG
