import Dec28BinaryUnit
import Dec28BinaryBoth
import Dec27CRBinaryInert
import LocalSolutions

/-! Cover every prime in a prescribed positive modulus and in the moving parameters. -/
namespace ThreeCubesResearch.BinaryRoot

open CRSplit SumOfThreeCubes

variable {n m q b t r l : ℤ} {M : ℕ}

def Cover (M : ℕ) (m : ℤ) : Prop :=
  ¬3∣m ∧ ∀ p : ℕ, p.Prime → p∣M → p≠3 → (p:ℤ)∣m

theorem cover (hM : 0<M) : ∃ m : ℕ, Cover M m := by
  obtain ⟨k,m,hm,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd hM.ne' 3 (by decide)
  refine ⟨m,by exact_mod_cast hm,?_⟩
  intro p hp dp h3
  rw [e] at dp
  apply Int.ofNat_dvd.mpr
  exact (hp.dvd_mul.mp dp).resolve_left (fun a =>
    h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow a)))

theorem Cover.include_prime (u : Cover M m) {p : ℕ} (hp : p.Prime)
    (d : (p:ℤ) ∣ 3*(M*b*q)*r) : (p:ℤ) ∣ 3*(m*b*q)*r := by
  have pr := Nat.prime_iff_prime_int.mp hp
  have h : (p:ℤ) ∣ 3 ∨ (p:ℤ) ∣ (M:ℤ) ∨ (p:ℤ) ∣ b ∨ (p:ℤ) ∣ q ∨ (p:ℤ) ∣ r := by
    simpa only [pr.dvd_mul,or_assoc] using d
  simp only [pr.dvd_mul,or_assoc]
  by_cases a : p=3
  · exact Or.inl (by rw [a];norm_num)
  exact h.imp_right (fun e => e.imp_left (fun f => u.2 p hp (Int.ofNat_dvd.mp f) a))

theorem marked_not_dvd (h : Chart n m q b r t) (i : Inert n q) : ¬q∣r := by
  intro d
  exact i.prime.not_isUnit (h.unit.isUnit_of_dvd' (dvd_mul_left q (m*b)) d)

theorem Chart.ne_r (h : Chart n m q b r t) (i : Inert n b) : r≠0 := by
  intro z
  exact i.prime.not_isUnit (h.unit.isUnit_of_dvd'
    (dvd_mul_of_dvd_left (dvd_mul_left b m) q) (by rw [z];exact dvd_zero _))

def Test (n : ℤ) (M : ℕ) (q b r t l : ℤ) : Prop :=
  n=t^3+first q b r l ^ 3+(b*r)^3*rem q r l ∧
  ∀ p : ℕ, ∀ [Fact p.Prime], (p:ℤ)∣3*(M*b*q)*r → Local p (rem q r l)

theorem Test.padic (a : Test n M q b r t l) {p : ℕ} [Fact p.Prime] (d : p∣M) :
    IsSumOfThreeCubes (n:ℤ_[p]) := by
  have dv := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr d) b) q) 3) r
  obtain ⟨w,hw⟩ := (a.2 p dv).2
  have e := congrArg (Int.castRingHom ℤ_[p]) a.1
  refine ⟨t,first q b r l,((b*r:ℤ):ℤ_[p])*w,?_⟩
  rw [mul_pow,hw]
  simpa using e

end ThreeCubesResearch.BinaryRoot
