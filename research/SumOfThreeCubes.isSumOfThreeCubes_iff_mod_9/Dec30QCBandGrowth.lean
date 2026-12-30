import Dec30QCBandCharge

/-! Uniform cubic height envelopes at every modulus and every bounded ratio. -/
namespace ThreeCubesResearch.QC

namespace Band
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter
variable {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

structure Growth (T : ℕ → Vec) (C : ℤ) : Prop where
  pos : 0 < C
  le : ∀ q : ℕ, 0 < q → sz (T q)^3 ≤ C*(q:ℤ)^4

theorem growth (s : Slow 1 3 T) : ∃ C, Growth T C := by
  obtain ⟨K,N,t⟩ := s
  obtain ⟨r,_,w⟩ := Finset.exists_max_image (Finset.range (N+1)) (fun q => sz (T q)^3)
    ⟨0,Finset.mem_range.mpr (by omega)⟩
  let C := max 1 (max K (sz (T r)^3))
  have pos : 0 < C := by unfold C;omega
  refine ⟨C,pos,fun q hq => ?_⟩
  by_cases e : N < q
  · exact (t q e).trans (mul_le_mul_of_nonneg_right (by unfold C;omega) (by positivity))
  exact (w _ (Finset.mem_range.mpr (by omega))).trans
    ((show sz (T r)^3 ≤ C by unfold C;omega).trans
      (le_mul_of_one_le_right pos.le (one_le_pow₀ (by exact_mod_cast hq))))

theorem shifted_growth (s : Slow 1 3 T) (D : ℤ) (A : Vec) :
    ∃ C, Growth (fun q => A-D • T q) C := by
  obtain ⟨C,_,N,h⟩ := Rotor.stretch s D A
  exact growth ⟨C,N,h⟩

theorem Growth.expand (g : Growth T C) (x : 0 < q) (y : q ≤ r) (z : r ≤ q*a) :
    max (sz (T q)) (sz (T r)) ^ 3 ≤ C*(a:ℤ)^4*(q:ℤ)^4 := by
  have u (j : ℕ) (h : 0 < j) (l : j ≤ q*a) : sz (T j)^3 ≤ C*(a:ℤ)^4*(q:ℤ)^4 := by
    apply (g.le j h).trans
    rw [mul_assoc,← mul_pow,mul_comm (a:ℤ)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast l : (j:ℤ) ≤ (q:ℤ)*a) _) g.pos.le
  rcases le_total (sz (T q)) (sz (T r)) with h|h
  · rw [max_eq_right h]
    exact u r (x.trans_le y) z
  rw [max_eq_left h]
  exact u q x (y.trans z)

def cut (C : ℤ) (a : ℕ) := 18^3*C*(a:ℤ)^4

theorem cut_pos (c : 0 < C) (h : 0 < a) : 0 < cut C a := by unfold cut;positivity

#print axioms growth
#print axioms shifted_growth
#print axioms Growth.expand
end
end Band

end ThreeCubesResearch.QC
