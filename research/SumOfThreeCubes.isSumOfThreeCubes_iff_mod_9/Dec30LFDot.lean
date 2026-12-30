import Dec30LFContact
import Dec29SevenResonance

/-! One short lift controls every projective linear form at the modulus. -/
namespace ThreeCubesResearch.LF

open Finset AddChar ZMod ComplexConjugate
open scoped Classical
set_option maxHeartbeats 1400000

noncomputable section

variable {q : ℕ} [NeZero q] {a b d t : ZMod q} {x y z r : ℤ} {v w u : Point q}

open Stride FX.Mesh DyadicCount LC

variable {n C M : ℤ} {j Q H : ℕ} {X Y Z W : Vec} {T : ℕ → Vec}

variable {V U : Vec} {L D B : ℕ}


omit [NeZero q] in
theorem close_of_lift (h : Touch n B X V) (a : (D:ℤ) = |3*n|) (nz : n ≠ 0)
    (c : FX.Mesh.congr (D*q) X Y) (d : B ∣ q)
    (f : (↑(D*q:ℕ):ℤ)^2 ∣ cube X-n) (g : (↑(D*q:ℕ):ℤ)^2 ∣ cube Y-n)
    (s : sz Y^3 ≤ M*(↑(D*q:ℕ):ℤ)^4) :
    Close (27*M*(D:ℤ)^4) q B X V := by
  refine ⟨dot V Y,h.transport a nz c d f g,?_⟩
  have z := sz_nonneg V
  apply (pow_le_pow_left₀ (abs_nonneg _) (Seven.dot_le V Y) 3).trans
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left s (by positivity : (0:ℤ) ≤ (3*sz V)^3)).trans
  rw [Nat.cast_mul]
  exact le_of_eq (by ring)

theorem planes_of_critical (h : Critical n) : Planes n := by
  by_cases nz : n = 0
  · subst n
    refine ⟨1,by decide,fun L _ => ⟨0,by simp [cube],?_⟩⟩
    intro q d V _
    refine ⟨0,by simp [dot],?_⟩
    have k := sz_nonneg V
    rw [abs_zero,zero_pow (by decide : (3:ℕ) ≠ 0)]
    positivity
  let D := (3*n).natAbs
  have dp : 0 < D := Int.natAbs_pos.mpr (by exact mul_ne_zero (by decide) nz)
  obtain ⟨T,row,slow⟩ := h
  obtain ⟨K,p,k⟩ := uniform slow
  refine ⟨27*K*(D:ℤ)^4,by positivity,?_⟩
  intro L l
  have t := row.precise (D*L) (by positivity)
  refine ⟨T (D*L),(pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr
    (dvd_mul_left L D)) 2).trans t,?_⟩
  intro q d V b
  have e := Nat.pos_of_dvd_of_pos d l
  have r := Nat.mul_dvd_mul_left D d
  have u : 0 < D*q := by positivity
  exact close_of_lift b (Int.natCast_natAbs _) nz
    (row.compatible (D*q) _ u (by positivity) r) dvd_rfl
    ((pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr r) 2).trans t)
    (row.precise _ u) (k _ u)

#print axioms close_of_lift
#print axioms planes_of_critical

end
end ThreeCubesResearch.LF
