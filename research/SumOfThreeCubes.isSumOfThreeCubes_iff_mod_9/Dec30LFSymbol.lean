import Dec30LFCharacter

/-! The Fourier multiplier is positive only near the origin in the original residue group. -/
namespace ThreeCubesResearch.LF

open Finset AddChar ZMod ComplexConjugate
open scoped Classical
set_option maxHeartbeats 1400000

noncomputable section

variable {q : ℕ} [NeZero q] {a b d t : ZMod q} {x y z r : ℤ} {v w u : Point q}

def penalty (a : ZMod q) : ℝ := 2-2*(stdAddChar a).re

def factor (r : ℤ) (u : Point q) : ℝ :=
  13-(r:ℝ)^2 * ∑ i, penalty (u i)

theorem wave_part (r : ℤ) (i : Fin 3) (u : Point q) :
    wave (fun v => part r v i) u =
    ((4-(r:ℝ)^2*penalty (u i):ℝ):ℂ)*wave (base r) u := by
  have f : wave (fun v => part r v i) u = 4*wave (base r) u + (r:ℂ)^2*
      (wave (fun v => base r (v+delta q i)) u +
        wave (fun v => base r (v+ -delta q i)) u - 2*wave (base r) u) := by
    unfold wave
    simp only [mul_sum,←sum_sub_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro v _
    rw [part_eq,sub_eq_add_neg v (delta q i)]
    push_cast
    ring
  have a : char u (-delta q i) = conj (stdAddChar (u i)) := by
    have t : pair u (-delta q i) = -u i := by
      rw [←pair_basis u i,pair,pair]
      simp [mul_neg]
    rw [char,t,chi_neg]
  have b : char u (delta q i) = stdAddChar (u i) := by rw [char,pair_basis]
  rw [f,wave_shift,wave_shift,neg_neg,a,b,←add_mul,add_comm (conj _),Complex.add_conj,penalty]
  push_cast
  ring

theorem wave_weight (r : ℤ) (u : Point q) :
    wave (weight r) u = (factor r u:ℂ)*wave (base r) u := by
  have w : wave (weight r) u = wave (base r) u +
      ∑ i, wave (fun v => part r v i) u := by
    simp only [wave,weight,Complex.ofReal_add,Complex.ofReal_sum,
      add_mul,sum_mul,sum_add_distrib]
    rw [sum_comm (s:=univ) (t:=univ (α:=Fin 3))]
  rw [w,factor,Fin.sum_univ_three,Fin.sum_univ_three]
  simp only [wave_part]
  push_cast
  ring

#print axioms wave_part
#print axioms wave_weight

end
end ThreeCubesResearch.LF
