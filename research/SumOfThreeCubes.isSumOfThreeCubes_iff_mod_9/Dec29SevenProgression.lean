import Dec29DyadicCountRow
import Dec29FXMeshBasis

/-! A nonzero common multiple of a short arithmetic progression is large. -/
namespace ThreeCubesResearch.Seven

def prodAP (a d : ℤ) : ℕ → ℤ
  | 0 => a
  | k+1 => prodAP a d k * (a + (↑k+1)*d)

variable {a d z : ℤ} {k : ℕ}

theorem shift_prod (a d : ℤ) (k : ℕ) :
    prodAP a d (k+1) = prodAP (a+d) d k * a := by
  induction k with
  | zero => simp [prodAP]; ring
  | succ k ih =>
    rw [prodAP,ih,prodAP]
    push_cast
    ring

theorem prod_factor (k : ℕ) (h : ∀ i : ℕ, i ≤ k → a+i*d ∣ z) :
    prodAP a d k ∣ z*d^k*(k.factorial : ℤ) := by
  induction k generalizing a with
  | zero => simpa [prodAP] using h 0 le_rfl
  | succ k ih =>
    have f := ih (a:=a) fun i hi => h i (by omega)
    have s := ih (a:=a+d) fun i hi => by
      rw [show a+d+i*d=a+↑(i+1:ℕ)*d by push_cast;ring]
      exact h _ (by omega)
    have p : prodAP a d (k+1) ∣ z*d^k*(k.factorial : ℤ)*(a+(↑k+1)*d) := by
      rw [prodAP]
      exact mul_dvd_mul_right f _
    have l : prodAP a d (k+1) ∣ z*d^k*(k.factorial : ℤ)*a := by
      rw [shift_prod]
      exact mul_dvd_mul_right s _
    rw [Nat.factorial_succ,pow_succ]
    push_cast
    rw [show z*(d^k*d)*((↑k+1)*↑k.factorial)=
      z*d^k*(k.factorial : ℤ)*(a+(↑k+1)*d)-z*d^k*(k.factorial : ℤ)*a by ring]
    exact dvd_sub p l

theorem prod_big (ha : 0< a) (hd : 0< d) (k : ℕ) :
    a^(k+1) ≤ prodAP a d k := by
  induction k with
  | zero => simp [prodAP]
  | succ k ih =>
    rw [pow_succ,prodAP]
    exact mul_le_mul ih (le_add_of_nonneg_right (by positivity)) ha.le
      ((by positivity : 0< a^(k+1)).le.trans ih)

theorem common_large (hd : 0< d) (ha : 0< a) (sz : 2*d*k ≤ a)
    (h : ∀ i : ℕ, i ≤ k → a+i*d ∣ z) (nz : z ≠ 0) : (2:ℤ)^k ≤ |z| := by
  have pos : 0< prodAP a d k := (by positivity : 0< a^(k+1)).trans_le (prod_big ha hd k)
  have l := Int.le_of_dvd (by positivity : 0 < |z*d^k*(k.factorial:ℤ)|)
    ((dvd_abs _ _).mpr (prod_factor k h))
  rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0< d^k),abs_of_pos (by positivity : 0< (k.factorial:ℤ))] at l
  have b : (k.factorial:ℤ) ≤ (k:ℤ)^k := by exact_mod_cast Nat.factorial_le_pow k
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℤ) < d^k * (k.factorial:ℤ))
  calc
    _ ≤ 2^k * (d^k * (k:ℤ)^k) := by gcongr
    _ = (2*d*(k:ℤ))^k := by rw [mul_pow,mul_pow];ring
    _ ≤ a^k := by gcongr
    _ ≤ a^(k+1) := by rw [pow_succ];exact le_mul_of_one_le_right (by positivity) (by omega)
    _ ≤ _ := by rw [← mul_assoc];exact (prod_big ha hd k).trans l

#print axioms common_large
#print axioms prod_factor
#print axioms prod_big

end ThreeCubesResearch.Seven
