import Dec30LGSeparate

/-! A bounded loss in a prime power is removed by increasing its exponent within the observation window. -/
namespace ThreeCubesResearch.LG

open Stride FX.Mesh DyadicCount
open scoped Classical
set_option maxHeartbeats 900000

noncomputable section

variable {n C K r : ℤ} {b q d t m s j k h Y L : ℕ}
  {U V W X Z : Vec} {T : ℕ → Vec}


open Finset
variable {N : Vec} {a c u v H B R : ℤ} {i : Fin 3}

variable {f g l z o J M D P : ℕ} {A E F G : Vec} {x y w : ℤ}

theorem power_split (p : ℤ) (hp : Prime p) (x y : ℤ) (j k : ℕ)
    (e : p^(j+k) ∣ x*y) : p^j ∣ x ∨ p^k ∣ y := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    by_cases z : p ∣ y
    · obtain ⟨u,rfl⟩ := z
      rw [←Nat.add_assoc,pow_succ',mul_left_comm] at e
      rcases ih u ((mul_dvd_mul_iff_left hp.ne_zero).mp e) with a|a
      · exact Or.inl a
      exact Or.inr (by rw [pow_succ'];exact mul_dvd_mul_left _ a)
    exact Or.inl (hp.pow_dvd_of_dvd_mul_right _ z
      ((pow_dvd_pow p (by omega : j ≤ j+k.succ)).trans e))

theorem extra (l : Nat.Prime d) (a : d ≤ Y) (c : d^j ≤ Y) (u : 600 ≤ Y) :
    ∃ k : ℕ, 600*Y < d^k ∧ d^(k+j) ≤ Y^4 := by
  have y : 0 < Y := by omega
  refine ⟨Nat.log d (600*Y)+1,Nat.lt_pow_succ_log_self l.one_lt _,?_⟩
  rw [pow_add,pow_succ]
  have e := Nat.pow_log_le_self d (by positivity : 600*Y ≠ 0)
  have z := Nat.mul_le_mul_right Y u
  exact (Nat.mul_le_mul (Nat.mul_le_mul (e.trans z) a) c).trans (by ring_nf;exact le_rfl)

theorem retain_power (l : Nat.Prime d) (a : 600*Y < d^k) (e : w ≠ 0)
    (b : |w| ≤ 200*(Y:ℤ)) (u : (↑(d^(k+j):ℕ):ℤ) ∣ 3*w*x) :
    (↑(d^j:ℕ):ℤ) ∣ x := by
  rw [Nat.cast_pow] at u ⊢
  have o : Prime (d:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  apply (power_split d o _ _ k j u).resolve_left
  intro f
  have p : (d:ℤ)^k ≤ |3*w| :=
    Int.le_of_dvd (abs_pos.mpr (mul_ne_zero (by decide) e)) ((dvd_abs _ _).mpr f)
  rw [abs_mul,abs_of_pos (by decide : (0:ℤ)<3)] at p
  have s : 600*(Y:ℤ) < (d:ℤ)^k := by exact_mod_cast a
  omega

theorem dot_change (s : Row n T) (v : Vec) (e : m ∣ q) (p : 0 < q) :
    (m:ℤ) ∣ dot v (T q)-dot v (T m) := by
  have t := Seven.dot_dvd v
    (show ∀ i, (m:ℤ) ∣ (T q-T m) i from
      s.compatible _ _ (Nat.pos_of_dvd_of_pos e p) p e)
  simp only [dot,Pi.sub_apply] at t ⊢
  convert t using 1
  ring

#print axioms retain_power
#print axioms extra

end
end ThreeCubesResearch.LG
