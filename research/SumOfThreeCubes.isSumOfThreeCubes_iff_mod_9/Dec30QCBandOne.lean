import Dec30QCBandVisit

/-! One rational local limit forces a pointwise cubic lower estimate on every other finite active support. -/
namespace ThreeCubesResearch.QC

namespace Band
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter
variable {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

def Cubic (T : ℕ → Vec) (S : Finset ℕ) (K : ℤ) :=
  0 < K ∧ ∀ q v, Supported S q → v ≠ 0 → Seven.parallel q v (T q) → (q:ℤ) ≤ K*sz v^3

theorem one (row : Row n T) (s : Slow 1 3 T) (nc : ∀ z : ℤ, z^3 ≠ n)
    (f : Active T S) (hp : p.Prime) (a : Rotor.RationalAt T p) : ∃ K, Cubic T S K := by
  obtain ⟨D,A,dn,ap⟩ := a
  obtain ⟨C,g⟩ := growth s
  obtain ⟨L,l,t⟩ := charge_zero row s nc f hp dn ap
  obtain ⟨K,k,w⟩ := charge_upper row s S D A
  let H := max L (cut C p*K)
  have m : 0 < H := l.trans_le (le_max_left ..)
  refine ⟨H,m,?_⟩
  intro q v h z u
  have j := sz_pos z
  by_cases e : charge D A v (T q)=0
  · exact (t q v h z u e).trans (mul_le_mul (le_max_left ..)
      (le_self_pow₀ j (by decide)) j.le m.le)
  obtain ⟨i,b,d⟩ := visit_anchor row g hp h.pos z u ap
  have vp := cut_pos g.pos hp.pos
  have b' := (Int.le_of_dvd (abs_pos.mpr e) ((dvd_abs ..).mpr d)).trans (w q v h z u)
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
  calc
    _ ≤ _ := b
    _ ≤ cut C p*sz v^3*(K*sz v^3) := mul_le_mul_of_nonneg_left b' (by positivity)
    _ = cut C p*K*(sz v^3)^2 := by ring
    _ ≤ H^2*(sz v^3)^2 := mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_self_pow₀ m (by decide))) (by positivity)
    _ = _ := (mul_pow ..).symm

#print axioms one
end
end Band

end ThreeCubesResearch.QC
