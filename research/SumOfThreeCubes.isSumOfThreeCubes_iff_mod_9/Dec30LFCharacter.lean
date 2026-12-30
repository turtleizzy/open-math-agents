import Dec30LFTensor

/-! Fourier characters of three coordinates and the effect of translating a weight. -/
namespace ThreeCubesResearch.LF

open Finset AddChar ZMod ComplexConjugate
open scoped Classical
set_option maxHeartbeats 1400000

noncomputable section

variable {q : ℕ} [NeZero q] {a b d t : ZMod q} {x y z r : ℤ} {v w u : Point q}

def pair (u v : Point q) : ZMod q := ∑ i, u i * v i

def char (u v : Point q) : ℂ := stdAddChar (pair u v)

omit [NeZero q] in
theorem pair_add (u v w : Point q) : pair u (v+w) = pair u v + pair u w := by
  simp [pair,mul_add,sum_add_distrib]

omit [NeZero q] in
theorem pair_basis (u : Point q) (i : Fin 3) : pair u (delta q i) = u i := by
  rw [pair,sum_eq_single i]
  · simp [delta]
  · intro j _ h
    simp [delta,Pi.single_eq_of_ne h]
  simp

omit [NeZero q] in
theorem pair_scale (a : ZMod q) (u v : Point q) : pair u (a • v) = a * pair v u := by
  unfold pair
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by rw [Pi.smul_apply,smul_eq_mul];ring

theorem chi_add (u v w : Point q) : char u (v+w) = char u v * char u w := by
  rw [char,pair_add,map_add_eq_mul]
  rfl

theorem chi_orth (v w : Point q) :
    (∑ u, char u v * conj (char u w)) = if v=w then (q:ℂ)^3 else 0 := by
  have h (u v : Point q) : char u v = HBMTranslatedGridParseval.base u v := by
    simp only [char,pair,Fin.sum_univ_three,HBMTranslatedGridParseval.base,
      Fin.prod_univ_three,map_add_eq_mul]
  simp_rw [h]
  exact HBMTranslatedGridParseval.orthogonal v w

theorem chi_neg (a : ZMod q) : stdAddChar (-a) = conj (stdAddChar a) := by
  have p : 0 < ringChar (ZMod q) := by rw [ZMod.ringChar_zmod_n]; exact NeZero.pos q
  rw [AddChar.starComp_apply p,AddChar.inv_apply',map_neg_eq_inv]

def wave (f : Point q → ℝ) (u : Point q) : ℂ := ∑ v, (f v:ℂ)*char u v

theorem wave_shift (f : Point q → ℝ) (w u : Point q) :
    wave (fun v => f (v+w)) u = char u (-w) * wave f u := by
  unfold wave
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight w) _ _ ?_
  intro v
  have s : char u (v+w)*char u (-w) = char u v := by rw [←chi_add,add_neg_cancel_right]
  change (f (v+w):ℂ)*char u v = char u (-w) * ((f (v+w):ℂ)*char u (v+w))
  rw [←s]
  ring

#print axioms chi_orth
#print axioms wave_shift

end
end ThreeCubesResearch.LF
