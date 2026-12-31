import Dec31SHWindow
import Dec29FXPlaneLines

/-! A common scalar restriction at many primes forces the product of their moduli to divide one quadratic norm. -/
namespace ThreeCubesResearch.Shared

set_option maxHeartbeats 800000
noncomputable section

variable {p w s k j : ℕ} {a b c d x y z n u v m : ℤ}


open Stride FX.Mesh DyadicCount Finset
open scoped Classical

variable {T : ℕ → Vec} {A B X Y Z V W : Vec} {D R S C K H δ t : ℤ}
  {q m₀ h u₀ r L : ℕ} {I : Finset ℕ}


theorem projections (r : LG.Reads T q V L) (u : LG.Reads T p V L)
    (h : |dot V (T q)| ≤ H) (g : |dot V (T p)| ≤ H)
    (f : ((L:ℤ)+1)*(2*H)<2^L) :
    dot V (T q)=dot V (T p) := by
  apply sub_eq_zero.mp
  apply FX.Plane.force_zero (N:=L)
  · intro i s t
    simpa only [sub_sub_sub_cancel_right] using dvd_sub (r _ s t) (u _ s t)
  have z := (abs_sub (dot V (T q)) (dot V (T p))).trans (add_le_add h g)
  rw [←two_mul] at z
  have l := lt_of_le_of_lt (mul_le_mul_of_nonneg_left z
    (by positivity : (0:ℤ) ≤ (L:ℤ)+1)) f
  rw [←Int.natCast_natAbs] at l
  exact_mod_cast l

theorem conjugate_norm (r : (p:ℤ) ∣ d-a-t*b) (u : (p:ℤ) ∣ t^2-δ) :
    (p:ℤ) ∣ (d-a)^2-δ*b^2 := by
  rw [show (d-a)^2-δ*b^2 = (d-a-t*b)*(d-a+t*b)+(t^2-δ)*b^2 by ring]
  exact dvd_add (dvd_mul_of_dvd_left r _) (dvd_mul_of_dvd_left u _)

theorem norm_limit (l : |x| ≤ H) (D a b δ : ℤ) :
    |(D*x-a)^2-δ*b^2| ≤ (|D| *H+|a|)^2+|δ| *b^2 := by
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (sq_nonneg _),abs_mul,abs_of_nonneg (sq_nonneg b)]
  apply add_le_add_left
  rw [←sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _) _ 2
  apply (abs_sub _ _).trans
  rw [abs_mul]
  exact add_le_add_left (mul_le_mul_of_nonneg_left l (abs_nonneg _)) _

theorem quadratic_size (nq : Anisotropic δ) (u : b≠0)
    (g : ∀ p ∈ I, Nat.Prime p) (h : |x| ≤ H)
    (r : ∀ p ∈ I, ∃ t : ℤ, (p:ℤ) ∣ D*x-a-t*b ∧ (p:ℤ) ∣ t^2-δ) :
    (∏ p ∈ I, (p:ℤ)) ≤ (|D| *H+|a|)^2+|δ| *b^2 := by
  have l : (D*x-a)^2-δ*b^2≠0 := by
    intro j
    exact nq b (D*x-a) (Or.inl u) (by linear_combination -j)
  have d : (∏ p ∈ I, (p:ℤ)) ∣ (D*x-a)^2-δ*b^2 := by
    rw [←Nat.cast_prod,Int.natCast_dvd]
    apply prod_primes_dvd _ (fun p e => (g p e).prime)
    intro p e
    obtain ⟨t,f,w⟩ := r p e
    exact Int.natCast_dvd.mp (conjugate_norm f w)
  exact (Int.le_of_dvd (abs_pos.mpr l) ((dvd_abs _ _).mpr d)).trans
    (norm_limit h _ _ _ _)

#print axioms quadratic_size
#print axioms projections

end
end ThreeCubesResearch.Shared
