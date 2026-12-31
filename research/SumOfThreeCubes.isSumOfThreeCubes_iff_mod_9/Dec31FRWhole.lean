import Dec29FXPlaneLines
import Mathlib.RingTheory.Int.Basic

/-! A finite family of prime powers detects small identities and integral squares. -/
namespace ThreeCubesResearch.FR

set_option maxHeartbeats 900000

/-- Fourth power of the greatest power of a given prime bounded by M. -/
def high (M p : ℕ) := p^(4 * Nat.log p M)

structure Frame (M : ℕ) : Prop where
  big : 16 ≤ M
  room : (M+1)*M^2000 < 2^M

variable {M p q : ℕ} {D A u v x y t : ℤ}

theorem high_bounds (hp : p.Prime) (le : p ≤ M) :
    M^2 < high M p ∧ high M p ≤ M^4 := by
  have z := Nat.log_pos hp.one_lt le
  have l := Nat.lt_pow_succ_log_self hp.one_lt M
  constructor
  · apply lt_of_lt_of_le ((Nat.pow_lt_pow_iff_left (show 2 ≠ (0 : ℕ) by decide)).mpr l)
    rw [← pow_mul]
    apply Nat.pow_le_pow_right hp.pos
    omega
  unfold high
  rw [mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self _ (hp.pos.trans_le le).ne') 4

theorem all_small (r : ∀ p : ℕ, p.Prime → p ≤ M → (high M p:ℤ) ∣ t)
    (h : 1 ≤ q) (z : q ≤ M) : (q:ℤ) ∣ t := by
  apply Int.natCast_dvd.mpr
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp d
  by_cases kz : k = 0
  · simp [kz]
  have a := (Nat.le_of_dvd h d).trans z
  have b := (Nat.le_self_pow kz p).trans a
  apply dvd_trans _ (Int.natCast_dvd.mp (r p hp b))
  have c : p^k ≤ high M p :=
    a.trans ((Nat.le_self_pow (by decide : 2 ≠ (0:ℕ)) M).trans (high_bounds hp b).1.le)
  exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right hp.one_lt).mp c)

theorem Frame.force (f : Frame M)
    (r : ∀ p : ℕ, p.Prime → p ≤ M → (high M p:ℤ) ∣ t)
    (s : |t| ≤ (M:ℤ)^2000) : t = 0 := by
  have u : t.natAbs ≤ M^2000 := by
    rw [← Int.natCast_natAbs] at s
    exact_mod_cast s
  exact FX.Plane.force_zero (fun _ h z => all_small r h z)
    ((Nat.mul_le_mul_left _ u).trans_lt f.room)

theorem no_pole (a : D ≠ 0) (s : |D| ≤ (M:ℤ)^2)
    (r : ∀ p : ℕ, p.Prime → p ≤ M → ∃ z : ℤ, (high M p:ℤ) ∣ A - D*z^2)
    (e : D*x^2 = A*y^2) (h : IsCoprime x y) (k : y ≠ 0) : IsUnit y := by
  have d : y^2 ∣ D :=
    (h.symm.pow (m:=2) (n:=2)).dvd_of_dvd_mul_right (by rw [e];exact dvd_mul_left _ _)
  have b : y.natAbs ≤ M := by
    have u : D.natAbs ≤ M^2 := by
      rw [← Int.natCast_natAbs] at s
      exact_mod_cast s
    have v := (Nat.le_of_dvd (Int.natAbs_pos.mpr a)
      (Int.natAbs_dvd_natAbs.mpr d)).trans u
    rw [Int.natAbs_pow] at v
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ (0:ℕ))).mp v
  by_contra bad
  have ny : y.natAbs ≠ 1 := by
    rw [Int.isUnit_iff] at bad
    omega
  obtain ⟨p,hp,g⟩ := Nat.exists_prime_and_dvd ny
  have pl := (Nat.le_of_dvd (Int.natAbs_pos.mpr k) g).trans b
  obtain ⟨z,l⟩ := r p hp pl
  have pr : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have py := Int.natCast_dvd.mpr g
  have u : ¬ (p:ℤ) ∣ x^2 - (y*z)^2 := by
    intro t
    have v : (p:ℤ) ∣ x := pr.dvd_of_dvd_pow ((dvd_sub_left
      (dvd_pow (dvd_mul_of_dvd_left py z) (by decide : 2 ≠ (0:ℕ)))).mp t)
    obtain ⟨i,j,f⟩ := h
    apply pr.not_isUnit
    apply isUnit_of_dvd_one
    rw [← f]
    exact dvd_add (dvd_mul_of_dvd_right v i) (dvd_mul_of_dvd_right py j)
  have small : (high M p:ℤ) ∣ D := by
    unfold high
    rw [Nat.cast_pow]
    apply pr.pow_dvd_of_dvd_mul_right _ u
    rw [show D * (x^2-(y*z)^2) = (A-D*z^2)*y^2 by linear_combination e]
    exact dvd_mul_of_dvd_left l _
  exact a (Int.eq_zero_of_abs_lt_dvd small (s.trans_lt (by exact_mod_cast (high_bounds hp pl).1)))

/-- A rational square with a compatible integral square at every tested
prime is the square of an integer. -/
theorem whole (a : D ≠ 0) (s : |D| ≤ (M:ℤ)^2)
    (r : ∀ p : ℕ, p.Prime → p ≤ M → ∃ z : ℤ, (high M p:ℤ) ∣ A - D*z^2)
    (e : D*u^2 = A*v^2) (g : v ≠ 0) : ∃ z : ℤ, u = v*z := by
  have pos := Int.gcd_pos_of_ne_zero_right u g
  obtain ⟨x,y,c,i,j⟩ := Int.exists_gcd_one pos
  have k : y ≠ 0 := left_ne_zero_of_mul (j ▸ g)
  have h : D*x^2 = A*y^2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 (show (↑(u.gcd v):ℤ) ≠ 0 by positivity))
    rw [mul_assoc, mul_assoc, ← mul_pow, ← mul_pow, ← i, ← j, e]
  obtain ⟨z,w⟩ : y ∣ x := (no_pole a s r h (Int.isCoprime_iff_gcd_eq_one.mpr c) k).dvd
  exact ⟨z,by rw [w] at i; linear_combination i-z*j⟩

#print axioms Frame.force
#print axioms whole

end ThreeCubesResearch.FR
