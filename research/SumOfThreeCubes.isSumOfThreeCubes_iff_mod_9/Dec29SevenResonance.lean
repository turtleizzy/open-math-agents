import Dec29DyadicCountRow
import Dec29FXMeshBasis

/-! A short vector in the gradient line forces constancy of a linear observable on multiples. -/
namespace ThreeCubesResearch.Seven

open Stride DyadicCount FX.Mesh

def parallel (q : ℕ) (v X : Vec) := ∃ c : ℤ, ∀ i, (q:ℤ)∣v i-c*(X i)^2

variable {q r : ℕ} {T : ℕ → Vec} {n D c R : ℤ} {A v X Y : Vec}

theorem dot_le (v X : Vec) : |dot v X| ≤ 3*sz v*sz X := by
  unfold dot
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add (pair v X 0 0) (pair v X 1 1))) (pair v X 2 2)).trans (by linarith))

theorem dot_dvd (v : Vec) (d : ∀ i, D∣X i) : D∣dot v X := by
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right (d 0) _) (dvd_mul_of_dvd_right (d 1) _))
    (dvd_mul_of_dvd_right (d 2) _)

theorem dot_diff (u : parallel q v X) (h : ∀ i, (q:ℤ)∣Y i-X i)
    (a : (q:ℤ)^2∣cube X-n) (b : (q:ℤ)^2∣cube Y-n) :
    (q:ℤ)^2∣3*(dot v X-dot v Y) := by
  obtain ⟨c,hc⟩ := u
  have e (i : Fin 3) : (q:ℤ)^2∣3*((v i-c*(X i)^2)*(Y i-X i)) := by
    rw [sq]
    exact dvd_mul_of_dvd_right (mul_dvd_mul (hc i) (h i)) _
  have m := dvd_sub (dvd_mul_of_dvd_right (second_order a b h) c) (dvd_add (dvd_add (e 0) (e 1)) (e 2))
  rw [show 3*(dot v X-dot v Y)=c*(3*polar (X-Y) X)-
    (3*((v 0-c*(X 0)^2)*(Y 0-X 0))+3*((v 1-c*(X 1)^2)*(Y 1-X 1))+
      3*((v 2-c*(X 2)^2)*(Y 2-X 2))) by simp [dot,polar]; ring]
  exact m

theorem freeze (row : Row n T) (hq : 0< q) (hr : 0< r)
    (u : parallel q v (T q)) (a : sz (T q) ≤ R) (b : sz (T (q*r)) ≤ R)
    (s : 18*sz v*R < (q:ℤ)^2) :
    dot v (T (q*r)) = dot v (T q) := by
  have d := row.compatible q (q*r) hq (by positivity) (dvd_mul_right _ _)
  have e : (q:ℤ)^2∣cube (T (q*r))-n := (pow_dvd_pow_of_dvd
    (Int.natCast_dvd_natCast.mpr (dvd_mul_right q r)) 2).trans (row.precise _ (by positivity))
  have j := dot_diff u d (row.precise _ hq) e
  by_contra ne
  have hh : (q:ℤ)^2 ≤ |3*(dot v (T q)-dot v (T (q*r)))| :=
    Int.le_of_dvd (abs_pos.mpr (mul_ne_zero (by decide) (sub_ne_zero.mpr (Ne.symm ne)))) ((dvd_abs _ _).mpr j)
  rw [abs_mul,abs_of_pos (by decide : (0:ℤ)<3)] at hh
  have f (Y : Vec) (t : sz Y ≤ R) := (dot_le v Y).trans (mul_le_mul_of_nonneg_left t
    (by have := sz_nonneg v;positivity))
  linarith [f _ a, f _ b,abs_sub (dot v (T q)) (dot v (T (q*r)))]

#print axioms dot_diff
#print axioms freeze

end ThreeCubesResearch.Seven
