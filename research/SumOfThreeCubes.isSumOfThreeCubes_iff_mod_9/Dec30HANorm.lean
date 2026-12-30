import Dec30HADirection

/-! A positive integer obtained from any representative is divisible by the modulus times its part coprime to the denominator. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

open Splice LC
variable {X Y V W U : Vec} {t : ℤ}

theorem Anchor.norm_dvd (x : Anchor n) (s : Cut x.D q g B) (u : Hit n x.points q X)
    (l : Fin 3) : (q:ℤ)*g ∣ normCoord n x.D x.A (x.D • X - x.A) l := by
  obtain ⟨t,z,d,k⟩ := x.classes s u
  have b := norm_pole x.good s z k rfl d l
  have v (V : Vec) : (g:ℤ) ∣ cross V (x.D • X - x.A) l := by
    have e : Same g (x.D • X - x.A) 0 := by
      intro i
      simpa only [sub_self,Pi.zero_apply,Pi.sub_apply] using (k.good i).sub (Int.ModEq.refl (x.A i))
    have f := (cross_same e V l).dvd
    rw [cross_swap]
    simpa only [cross_zero,Pi.zero_apply,zero_sub,Pi.neg_apply] using f
  rw [←s.int_eq,show (g:ℤ)*B*g=(B:ℤ)*g^2 by ring]
  apply (s.bcop s.dg).pow_right.mul_dvd b
  exact dvd_add (pow_dvd_pow_of_dvd (v _) _)
    (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (dvd_mul_of_dvd_right (v _) _) _) _)

theorem Anchor.norm_joint (x : Anchor n) (s : Cut x.D q g B) (s' : Cut x.D r a b)
    (u : Hit n x.points q X) (v : Hit n x.points r X) (c : q.Coprime r) (l : Fin 3) :
    ((q:ℤ)*g)*((r:ℤ)*a) ∣ normCoord n x.D x.A (x.D • X - x.A) l := by
  have co : IsCoprime (q:ℤ) (r:ℤ) := by simpa [Int.isCoprime_iff_nat_coprime] using c
  have t := co.mul_left (co.of_isCoprime_of_dvd_left
    (show (g:ℤ) ∣ q by rw [←s.int_eq];exact dvd_mul_right ..))
  exact (t.mul_right (t.of_isCoprime_of_dvd_right
    (show (a:ℤ) ∣ r by rw [←s'.int_eq];exact dvd_mul_right ..))).mul_dvd
      (x.norm_dvd s u l) (x.norm_dvd s' v l)

theorem norm_nonzero (h : Good n D A) (X : Vec) :
    ∃ l, 0 < normCoord n D A (D • X - A) l := by
  have e : D • X - A ≠ 0 := by
    intro c
    exact h.not_dvd (h.units 0) ⟨X 0,congrFun (sub_eq_zero.mp c).symm 0⟩
  have dn : D ≠ 0 := by
    intro c
    have b := h.big
    simp [c] at b
  have d := neg_pos.mpr (negative h.big)
  rcases transverse h.pair e with u | u
  · obtain ⟨l,k⟩ := exists_coord (mt swap_zero u)
    exact ⟨l,add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero k) (by positivity)⟩
  obtain ⟨l,k⟩ := exists_coord (mt swap_zero u)
  exact ⟨l,add_pos_of_nonneg_of_pos (sq_nonneg _)
    (mul_pos d (sq_pos_of_ne_zero (mul_ne_zero dn k)))⟩

#print axioms Anchor.norm_dvd
#print axioms Anchor.norm_joint
#print axioms norm_nonzero

end
end ThreeCubesResearch.HA
