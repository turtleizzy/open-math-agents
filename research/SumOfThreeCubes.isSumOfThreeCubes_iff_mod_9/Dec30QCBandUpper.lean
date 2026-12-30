import Dec30QCBandPeel

/-! The affine constant of a gradient observable at any supported modulus costs at most cubic height. -/
namespace ThreeCubesResearch.QC

namespace Band
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter
variable {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem growth_cut (g : Growth T C) (l : 0 < L) (h : 0 < H)
    (p : 0 < r) (t : (r:ℤ)^2 ≤ L*H^3) :
    sz (T r) ≤ C*L^2*H^2 := by
  have c := g.pos
  have u : 1 ≤ C*L^2 := show 0 < C*L^2 from by positivity
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  calc
    _ ≤ C*((r:ℤ)^2)^2 := by simpa only [← pow_mul] using g.le r p
    _ ≤ C*(L*H^3)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) t _) c.le
    _ = C*L^2*(H^2)^3 := by ring
    _ ≤ (C*L^2)^3*(H^2)^3 := mul_le_mul_of_nonneg_right
      (le_self_pow₀ u (by decide)) (by positivity)
    _ = _ := (mul_pow _ _ _).symm

theorem charge_upper (row : Row n T) (s : Slow 1 3 T) (S : Finset ℕ) (D : ℤ) (A : Vec) :
    ∃ K : ℤ, 0 < K ∧ ∀ q v, Supported S q → v ≠ 0 → Seven.parallel q v (T q) →
      |charge D A v (T q)| ≤ K*sz v^3 := by
  obtain ⟨C,g⟩ := growth s
  obtain ⟨F,w⟩ := shifted_growth s D A
  obtain ⟨a,_,b⟩ := Bound.exists S 0
  let L := cut C a*a^2
  have lp : 0 < L := mul_pos (cut_pos g.pos b.1) (pow_pos (by exact_mod_cast b.1) _)
  have fp := w.pos
  refine ⟨3*(F*L^2),by positivity,?_⟩
  intro q v t z u
  obtain ⟨r,rw',h,e⟩ := peel row g b t z u
  have br := growth_cut w lp (sz_pos z) rw'.pos h
  have vz := sz_pos z
  rw [charge,e,← charge,as_dot,swap_dot]
  exact (Seven.dot_le _ _).trans
    ((mul_le_mul_of_nonneg_left br (by positivity : 0 ≤ 3*sz v)).trans_eq (by ring))

#print axioms growth_cut
#print axioms charge_upper
end
end Band

end ThreeCubesResearch.QC
