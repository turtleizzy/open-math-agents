import Dec30QCDrawLoss

/-! A decomposition for bounding weighted sums over moduli with prescribed prime support. -/
namespace ThreeCubesResearch.QC

namespace Draw

open Finset

variable {q k n R : ℕ}

def rad (q : ℕ) := ∏ p ∈ q.primeFactors, p

theorem rad_pos (q : ℕ) : 0 < rad q :=
  prod_pos fun _ e => (Nat.mem_primeFactors.mp e).1.pos

theorem rad_le (hq : 0 < q) : rad q ≤ q :=
  Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd _)

theorem support (h : rad q ∣ R) (hq : 0 < q) :
    ∀ p : ℕ, Nat.Prime p → p ∣ q → p ∣ R := by
  intro p hp d
  exact dvd_trans (dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hp,d,hq.ne'⟩)) h

theorem support_power (h : rad q ∣ R) (hq : 0 < q) : q ∣ R^q := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p j hp d
  by_cases z : j=0
  · simp [z]
  have b : j ≤ q := (Nat.lt_pow_self hp.one_lt).le.trans (Nat.le_of_dvd hq d)
  exact dvd_trans (pow_dvd_pow_of_dvd (support h hq p hp (dvd_trans (dvd_pow_self _ z) d)) _)
    (pow_dvd_pow _ b)

def part (k q : ℕ) := Nat.findGreatest (fun u => u^k ∣ q) q
def rem (k q : ℕ) := q / (part k q)^k

theorem part_pos (k : ℕ) (hq : 0 < q) : 0 < part k q :=
  Nat.findGreatest_pos.mpr ⟨1,by decide,hq,by simp⟩

theorem part_dvd (k : ℕ) (hq : 0 < q) : (part k q)^k ∣ q :=
  Nat.findGreatest_spec (P:=fun u => u^k ∣ q) (m:=1) hq (by simp)

theorem reassemble (k : ℕ) (hq : 0 < q) : rem k q * (part k q)^k = q :=
  Nat.div_mul_cancel (part_dvd k hq)

theorem powerfree (hk : 0 < k) (hq : 0 < q) (h : rad q ∣ R) :
    rem k q ∣ R^k := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p j hp d
  by_cases z : j=0
  · simp [z]
  have f : p ∣ q := dvd_trans (dvd_trans (dvd_pow_self _ z) d)
    (Nat.div_dvd_of_dvd (part_dvd k hq))
  have b : j < k := by
    by_contra! b
    have t : (p * part k q)^k ∣ q := by
      rw [mul_pow]
      exact dvd_trans (mul_dvd_mul_right (dvd_trans (pow_dvd_pow _ b) d) _)
        (dvd_of_eq (reassemble k hq))
    have v : p*part k q ≤ q := Nat.le_of_dvd hq (dvd_trans (dvd_pow_self _ hk.ne') t)
    have u : p*part k q ≤ part k q := Nat.le_findGreatest v t
    exact (lt_of_lt_of_le (lt_mul_of_one_lt_left (part_pos k hq) hp.one_lt) u).false
  exact dvd_trans (pow_dvd_pow_of_dvd (support h hq p hp f) _) (pow_dvd_pow _ b.le)

theorem rem_pair_inj (s : Finset ℕ) (k : ℕ) (pos : ∀ q ∈ s, 0 < q) :
    Set.InjOn (fun q => (rem k q, part k q)) (s:Set ℕ) := by
  intro x hx y hy e
  exact (reassemble k (pos x hx)).symm.trans
    ((congrArg (fun t => t.1*t.2^k) e).trans (reassemble k (pos y hy)))

#print axioms powerfree
#print axioms support_power

end Draw

end ThreeCubesResearch.QC
