import Dec30HABandMark

/-! A lifted reading is a gradient multiple simultaneously at the common multiplier and the square pole part. -/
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


def form (A : Vec) (l : Fin 3) (x y w : ℤ) (h : ℕ) (t : ℤ) : Vec →ₗ[ℤ] ℤ :=
  t • direct A + (w*h*Block.coeff A l) • Port.transverse l x y

theorem value (A V : Vec) (l : Fin 3) (x y w : ℤ) (h : ℕ) (t : ℤ) :
    form A l x y w h t V = t*polar V A + w*h*Block.coeff A l*reading l x y V := rfl

theorem Mark.transfer (m : Mark n D A U l Q x y z) (v : ((Q*Q:ℕ):ℤ) ∣ t-w*h*z)
    (a : ((Q*Q:ℕ):ℤ) ∣ 3*polar V U) (b : (h:ℤ) ∣ 3*polar V A)
    (c : h.Coprime (Q*Q)) : ((h*(Q*Q):ℕ):ℤ) ∣ 3*form A l x y w h t V := by
  rw [value,Nat.cast_mul]
  have co : IsCoprime (h:ℤ) ((Q*Q:ℕ):ℤ) := by simpa only [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast] using c
  apply co.mul_dvd
  · rw [mul_add,mul_left_comm 3 t]
    exact dvd_add (dvd_mul_of_dvd_right b _)
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _) _)
  obtain ⟨a',ea⟩ := m.lift V a
  obtain ⟨v',ev⟩ := v
  exact ⟨w*h*a'+3*v'*polar V A,by linear_combination w*h*ea+3*polar V A*ev⟩

theorem Mark.active (m : Mark n D A U l Q x y z) (c : h.Coprime (Q*Q))
    (e : w ≠ 0) (nz : Block.coeff A l ≠ 0)
    (s : |w| * |Block.coeff A l|^2 < (Q:ℤ)) (t : ℤ) :
    ¬((Q*Q:ℕ):ℤ) ∣ form A l x y w h t (offset D A U) := by
  intro bad
  rw [value] at bad
  have d := (dvd_add_right (dvd_mul_of_dvd_right m.tangent t)).mp bad
  have co : IsCoprime ((Q*Q:ℕ):ℤ) (h:ℤ) := by
    simpa only [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast] using c.symm
  rw [show w*h*Block.coeff A l*reading l x y (offset D A U) =
      h*(w*Block.coeff A l*reading l x y (offset D A U)) by ring] at d
  obtain ⟨j,y',k,g⟩ := m.cancel (co.dvd_of_dvd_mul_left d)
  have v := Int.le_of_dvd
    (abs_pos.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero e nz) y') nz)) ((dvd_abs ..).mpr g)
  rw [Nat.cast_mul,abs_mul,abs_mul,abs_mul,
    show |w| * |Block.coeff A l| * |j| * |Block.coeff A l| =
      |w| * |Block.coeff A l|^2 * |j| by ring] at v
  exact v.not_gt ((mul_lt_mul_of_pos_right s (abs_pos.mpr y')).trans_le
    (mul_le_mul_of_nonneg_left k (by positivity)))

theorem Mark.bound (m : Mark n D A U l Q x y z)
    (a : |t| ≤ (H:ℤ)) (b : |w| *h*Q ≤ (H:ℤ)) (V : Vec) :
    |3*form A l x y w h t V| ≤ cost A l*H*sz V := by
  rw [value,mul_add,mul_left_comm 3 t]
  apply (abs_add_le ..).trans
  rw [abs_mul t,abs_mul (3:ℤ) (w*h*Block.coeff A l*_),abs_mul (w*h*Block.coeff A l),
    abs_mul (w*h),abs_mul w,abs_of_pos (by decide : (0:ℤ)<3),
    abs_of_nonneg (Int.natCast_nonneg h),←mul_assoc (3:ℤ)]
  have d := mul_le_mul a (polar_size A V) (abs_nonneg _) (by positivity)
  have u := mul_le_mul_of_nonneg_left (reading_size l m.left m.right V)
    (show (0:ℤ) ≤ 3*(|w| * h * |Block.coeff A l|) by positivity)
  refine (add_le_add d u).trans ?_
  have e := mul_le_mul_of_nonneg_right b
    (mul_nonneg (abs_nonneg (Block.coeff A l)) (sz_nonneg V))
  unfold Port.cost
  linarith only [e,mul_nonneg (Int.natCast_nonneg H) (sz_nonneg V)]

#print axioms Mark.transfer
#print axioms Mark.active
#print axioms Mark.bound


end Band

end
end ThreeCubesResearch.HA
