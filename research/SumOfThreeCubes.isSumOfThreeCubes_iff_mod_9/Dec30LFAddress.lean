import Dec30LFDot

/-! A phase translated by the cubic carry is the scalar value of a contact direction. -/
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
theorem touch_of_scale (e : (q:ℤ)^2 ∣ cube X-n)
    (h : ∀ i, (V i:ZMod q) = (a • linear q X) i) : Touch n q X V := by
  have k : (cube X:ZMod q) = n := sub_eq_zero.mp (by
    rw [←Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans e)
  intro i
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold dot
  push_cast
  simp only [h,Pi.smul_apply,smul_eq_mul,linear,←k,cube]
  push_cast
  ring

omit [NeZero q] in
theorem linear_down (c : FX.Mesh.congr q X Y) : linear q X = linear q Y := by
  ext i
  have h : (X i:ZMod q) = Y i := sub_eq_zero.mp (by
    rw [←Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact c i)
  simp only [linear,h]

theorem phase_value (f : (q:ℤ)^2 ∣ cube X-n)
    (e : Y+(q:ℤ) • W = X) (s : (q:ℤ) ∣ n-cube Y)
    (t : ∀ i, (V i:ZMod q) = (a • linear q Y) i) :
    (dot V W:ZMod q) = a * carry n q Y := by
  rw [←(carry_iff s W).mpr (by rw [e];exact f),←pair_scale]
  simp only [dot,pair,Fin.sum_univ_three]
  push_cast
  simp only [t]
  ring

theorem phase_small (f : (q:ℤ)^2 ∣ cube X-n)
    (e : Y+(q:ℤ) • W = X) (s : (q:ℤ) ∣ n-cube Y)
    (t : ∀ i, (V i:ZMod q) = (a • linear q Y) i)
    (l : (q:ℤ)*q ∣ dot V X-z) :
    (q:ℤ)*|(a * carry n q Y).valMinAbs| ≤ |z| + |dot V Y| := by
  obtain ⟨j,u⟩ := l
  have w : (q:ℤ)*(dot V W-(q:ℤ)*j) = z-dot V Y := by
    rw [←e] at u
    simp only [dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at u ⊢
    linear_combination u
  have k := centered_le (a * carry n q Y) (dot V W-(q:ℤ)*j) (by
    simp [phase_value f e s t])
  apply (mul_le_mul_of_nonneg_left k (Int.natCast_nonneg _)).trans
  rw [←abs_of_nonneg (Int.natCast_nonneg q),←abs_mul,abs_of_nonneg (Int.natCast_nonneg q),w]
  exact abs_sub _ _

#print axioms touch_of_scale
#print axioms phase_small

end
end ThreeCubesResearch.LF
