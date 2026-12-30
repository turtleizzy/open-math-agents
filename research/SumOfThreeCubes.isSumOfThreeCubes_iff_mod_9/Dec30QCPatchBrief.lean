import Dec30QCPatchAnchor

/-! A coefficient small by a polynomial factor forces an exact linear equality on many multiples. -/
namespace ThreeCubesResearch.QC

namespace Patch
noncomputable section
open Stride DyadicCount FX.Mesh
variable {n D K w c z t : ℤ} {A U V W v N : Vec} {T : ℕ → Vec}
variable {Z X p q d B Q L C G G₀ R Y M H r g h : ℕ}

variable {u : Vec} {m : ℕ}

def Brief (X q : ℕ) (u : Vec) : Prop := (18:ℤ)^3*X^13*sz u^3 < (q:ℤ)^2

theorem Brief.size (a : Brief X q u) (x : 0 < X) : sz u ≤ (q:ℤ)^2 := by
  have h := sz_nonneg u
  by_cases w : sz u=0
  · rw [w]
    positivity
  have p : (1:ℤ) ≤ 18^3*(X:ℤ)^13 := one_le_mul_of_one_le_of_one_le
    (by decide) (one_le_pow₀ (by exact_mod_cast x))
  exact (le_self_pow₀ (by omega : (1:ℤ) ≤ sz u) (by decide : (3:ℕ) ≠ 0)).trans
    ((le_mul_of_one_le_left (by positivity) p).trans a.le)

theorem Brief.gap (a : Brief X q u) (pq : 0 < q) (b : K^3 ≤ (X:ℤ)^13*q^4) :
    18*sz u*K < (q:ℤ)^2 := by
  by_contra! bad
  have p : ((q:ℤ)^2)^3 ≤ (18*sz u*K)^3 := pow_le_pow_left₀ (by positivity) bad _
  have := sz_nonneg u
  apply (lt_irrefl (((q:ℤ)^2)^3))
  calc
    ((q:ℤ)^2)^3 ≤ (18*sz u*K)^3 := p
    _ = 18^3*sz u^3*K^3 := by ring
    _ ≤ 18^3*sz u^3*((X:ℤ)^13*q^4) := mul_le_mul_of_nonneg_left b (by positivity)
    _ = 18^3*(X:ℤ)^13*sz u^3*q^4 := by ring
    _ < (q:ℤ)^2*q^4 := mul_lt_mul_of_pos_right a (by positivity)
    _ = ((q:ℤ)^2)^3 := by ring

theorem Brief.freeze (a : Brief X q u) (f : Row n T) (hr : R < q)
    (b : ∀ r : ℕ, R < r → sz (T r)^3 ≤ (X:ℤ)*r^4)
    (l : Seven.parallel q u (T q)) (pm : 0 < m) (sm : m ≤ X^3) :
    dot u (T (q*m))=dot u (T q) := by
  have pq := Nat.zero_lt_of_lt hr
  have upper (r : ℕ) (p : 0 < r) (t : r ≤ X^3) :
      sz (T (q*r))^3 ≤ (X:ℤ)^13*q^4 := by
    have h := b _ (hr.trans_le (Nat.le_mul_of_pos_right _ p))
    rw [Nat.cast_mul] at h
    apply h.trans
    rw [show (X:ℤ)^13*q^4=X*((q:ℤ)*X^3)^4 by ring]
    gcongr
    exact_mod_cast t
  apply Seven.freeze f pq pm l (le_max_left _ _) (le_max_right _ _)
  apply a.gap pq
  rcases le_total (sz (T q)) (sz (T (q*m))) with h|h
  · rw [max_eq_right h]
    exact upper m pm sm
  · rw [max_eq_left h]
    simpa using upper 1 (by decide) (show 1 ≤ X^3 from Nat.le_trans pm sm)

#print axioms Brief.freeze

end
end Patch

end ThreeCubesResearch.QC
