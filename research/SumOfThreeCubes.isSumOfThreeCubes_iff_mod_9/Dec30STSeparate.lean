import Dec30STOrder
import Dec30STAux

/-! A simple root separates all three Frobenius blocks modulo the characteristic. -/
namespace ThreeCubesResearch.ST

open Polynomial Finset Function NX.Step

set_option maxHeartbeats 1600000

variable {F : Type*} [Field F] {a b p k t d : ℕ} [CharP F p]

theorem zone {z : F} {f : F[X]} (u : 3*k+1=p) (v : a≤ k)
    (r : rootMultiplicity z f=1) (c : Slot a b → F) {m : ℕ} (w : m≤2*k)
    (n : shape p c * f^m ≠ 0) :
    m ≤ rootMultiplicity z (shape p c * f^m)%p ∧
      rootMultiplicity z (shape p c * f^m)%p < m+k := by
  have nf : f≠0 := by rintro rfl; simp at r
  have nc := left_ne_zero_of_mul n
  obtain ⟨q,l,h,i⟩ := sparse nc (zero_jet _ _) z p
  rw [times_power nf nc,r,mul_one,h,add_assoc,add_comm (p*q),
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show l+m< p by omega)]
  omega

theorem nonzero (u : 3*k+1=p) (v : a≤ k) {z : F} {f : F[X]}
    (r : rootMultiplicity z f=1) {c : Triple F a b} (h : c≠0) :
    probe p k f c ≠ 0 := by
  have nf : f≠0 := by rintro rfl; simp at r
  have w : a≤ p := by omega
  have nz (m : ℕ) {d : Slot a b → F} (hn : d≠0) :
      shape p d * f^m ≠ 0 := mul_ne_zero (shape_ne w hn) (pow_ne_zero m nf)
  have l : shape p c.1 ≠ 0 ∨ shape p c.2.1 * f^k ≠ 0 ∨ shape p c.2.2 * f^(2*k) ≠ 0 := by
    by_cases i : c.1=0
    · by_cases j : c.2.1=0
      · exact .inr (.inr (nz _ (fun m => h (Prod.ext i (Prod.ext j m)))))
      exact .inr (.inl (nz _ j))
    exact .inl (shape_ne w i)
  have lo (n : shape p c.1 ≠ 0) : rootMultiplicity z (shape p c.1)%p < k := by
    simpa using (zone u v r c.1 (Nat.zero_le _) (by simpa using n)).2
  have mid := zone u v r c.2.1 (show k≤2*k by omega)
  have hi := zone u v r c.2.2 le_rfl
  apply no_tie z l
  · intro i j e
    have s := lo i
    rw [e] at s
    exact (mid j).1.not_gt s
  · intro i j e
    have s := lo i
    rw [e] at s
    have := (hi j).1
    omega
  intro i j e
  have s := (mid i).2
  rw [e] at s
  have := (hi j).1
  omega

#print axioms nonzero

end ThreeCubesResearch.ST
