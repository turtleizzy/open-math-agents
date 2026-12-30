import Dec30HAPortMoment

/-! A short linear reading with a controlled reduction modulo the square pole factor. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

open LC SumOfThreeCubes
variable {p M Q : ℕ} {X Y V W U : Vec} {l : Fin 3} {z t x y : ℤ}

def component (A U : Vec) (l : Fin 3) (i : Fin 3) := A l^2*U i^2 - U l^2*A i^2

def reading (l : Fin 3) (x y : ℤ) (V : Vec) := x*V (l+1)+y*V (l+2)

theorem skew_value (A U V : Vec) (l : Fin 3) :
    skew A U l V = reading l (component A U l (l+1)) (component A U l (l+2)) V := by
  have rot (Y : Vec) :
      polar V Y=V l*Y l^2+V (l+1)*Y (l+1)^2+V (l+2)*Y (l+2)^2 := by
    fin_cases l
    · rfl
    · change _ = V 1*Y 1^2 + V 2*Y 2^2 + V 0*Y 0^2
      unfold polar;ring
    · change _ = V 2*Y 2^2 + V 0*Y 0^2 + V 1*Y 1^2
      unfold polar;ring
  unfold skew reading component
  rw [rot,rot]
  ring

def Aligned (A U : Vec) (l : Fin 3) (B : ℕ) (x y : ℤ) : Prop :=
  (B:ℤ) ∣ x * component A U l (l+2) - y * component A U l (l+1)

theorem Aligned.both (h : Aligned A U l B x y) (V : Vec) :
    (B:ℤ) ∣ x*skew A U l V - component A U l (l+1)*reading l x y V ∧
    (B:ℤ) ∣ y*skew A U l V - component A U l (l+2)*reading l x y V := by
  obtain ⟨a,e⟩ := h
  rw [skew_value]
  unfold reading
  exact ⟨⟨a*V (l+2),by linear_combination V (l+2)*e⟩,
    ⟨-a*V (l+1),by linear_combination -V (l+1)*e⟩⟩

theorem Aligned.cross (h : Aligned A U l B x y) (V W : Vec) :
    (B:ℤ) ∣ reading l x y V * skew A U l W - reading l x y W * skew A U l V := by
  obtain ⟨a,e⟩ := h
  rw [skew_value,skew_value]
  unfold reading
  refine ⟨a*(V (l+1)*W (l+2)-W (l+1)*V (l+2)),?_⟩
  linear_combination (V (l+1)*W (l+2)-W (l+1)*V (l+2))*e

theorem reading_size (l : Fin 3) (u : |x| ≤ (Q:ℤ)) (v : |y| ≤ (Q:ℤ)) (V : Vec) :
    |reading l x y V| ≤ 2*(Q:ℤ)*sz V := by
  unfold reading
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,two_mul,add_mul]
  exact add_le_add (mul_le_mul u (coord ..) (abs_nonneg _) (by positivity))
    (mul_le_mul v (coord ..) (abs_nonneg _) (by positivity))

theorem reading_nonzero (eq : cube A=n*D^3) (top : (B:ℤ) ∣ cube U-n)
    (a : (B:ℤ) ∣ polar (offset D A U) A) (u : IsCoprime (B:ℤ) (A l))
    (d : (B:ℤ) ∣ D^k) (nz : Block.coeff A l ≠ 0) (h : Aligned A U l B x y)
    (e : x≠0 ∨ y≠0) (r : |x| ≤ (Q:ℤ)) (s : |y| ≤ (Q:ℤ))
    (g : Q = B.sqrt) (b : |Block.coeff A l| < (Q:ℤ)) :
    ¬ (B:ℤ) ∣ reading l x y (offset D A U) := by
  intro v
  have w (m j : ℤ) (c : (B:ℤ) ∣ m*skew A U l (offset D A U)-j*reading l x y (offset D A U))
      (p : m≠0) (z : |m| ≤ (Q:ℤ)) : False := by
    have y := (dvd_sub_left (dvd_mul_of_dvd_right v j)).mp c
    have l' := skew_cancel eq top a u d y
    have r' := Int.le_of_dvd (abs_pos.mpr (mul_ne_zero p nz)) ((dvd_abs ..).mpr l')
    rw [abs_mul] at r'
    have q : (Q:ℤ)^2 ≤ B := by rw [g];exact_mod_cast Nat.sqrt_le' B
    exact (r'.trans (mul_le_mul_of_nonneg_right z (abs_nonneg _))).not_gt
      ((mul_lt_mul_of_pos_left b ((abs_nonneg _).trans_lt b)).trans_le (by rwa [←sq]))
  exact e.elim (fun p => w _ _ (h.both _).1 p r) (fun p => w _ _ (h.both _).2 p s)

#print axioms reading_nonzero
#print axioms Aligned.cross

end
end ThreeCubesResearch.HA
