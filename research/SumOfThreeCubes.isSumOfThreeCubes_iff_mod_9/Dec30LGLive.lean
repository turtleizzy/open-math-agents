import Dec30LGScale

/-! A failure of all small residues would require an odd multiplier at every site, even after adjoining powers of three. -/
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

theorem power_band (u : 1 < d) (e : d ≤ Y) (k : ℕ) :
    ∃ j : ℕ, Y^k ≤ d^j ∧ d^j ≤ Y^(k+1) := by
  have p : 0 < Y := by omega
  refine ⟨Nat.log d (Y^k)+1,(Nat.lt_pow_succ_log_self u _).le,?_⟩
  rw [pow_succ,pow_succ]
  exact Nat.mul_le_mul (Nat.pow_log_le_self d (by positivity : Y^k ≠ 0)) e

theorem Plane.live (a : Plane T b Y N) (s : Row n T) (p : 0 < m) (l : m ≤ Y^34) :
    Alive T (b*m) N := by
  by_contra e
  have h := a.yp
  have u := a.low
  obtain ⟨j,x,y⟩ := power_band (by decide : 1 < (2:ℕ)) (by omega : 2 ≤ Y) 15
  have f : Flat T (b*m) Y (2^j) N := by
    refine ⟨a.nz,u,x,fun t g k => ?_⟩
    have t0 := mul_pos p g
    have z : m*t ≤ Y^39 :=
      (Nat.mul_le_mul l k).trans (le_of_eq (pow_add Y 34 5).symm)
    have d : m*t*2^j ≤ Y^55 :=
      (Nat.mul_le_mul z y).trans (le_of_eq (pow_add Y 39 16).symm)
    have w : m*t ≤ Y^55 := z.trans (pow_le_pow_right₀ h (by decide))
    obtain ⟨V,v⟩ := a.pick t0 w
    have r : ¬Alive T (b*(m*t)) N := fun o =>
      e (o.down s (mul_pos a.base t0) (Nat.mul_dvd_mul_left _ (dvd_mul_right _ _)))
    have b0 := (a.keep s t0 r v d).2
    rw [←mul_assoc b] at b0
    refine ⟨V,⟨g,?_,?_,?_⟩,a.first t0 w v⟩
    · rw [mul_assoc];exact v
    · rw [mul_assoc];exact a.gain t0 w
    rw [mul_assoc b m t]
    exact b0
  have d : m*Y^4 ≤ Y^55 :=
    (Nat.mul_le_mul_right _ l).trans ((le_of_eq (pow_add Y 34 4).symm).trans
      (pow_le_pow_right₀ h (by decide)))
  exact a.miss ((f.read s (mul_pos a.base p)).base p d)

theorem Plane.live3 (a : Plane T b Y N) (s : Row n T) (p : 0 < m) (l : m ≤ Y^34)
    (j : ℕ) : Alive T (b*m*3^j) N :=
  (a.live s p l).odd s (mul_pos a.base p) (fun d =>
    (by decide : ¬ (2:ℕ) ∣ 3) (Nat.prime_two.dvd_of_dvd_pow d))

#print axioms Plane.live
#print axioms Plane.live3

end
end ThreeCubesResearch.LG
