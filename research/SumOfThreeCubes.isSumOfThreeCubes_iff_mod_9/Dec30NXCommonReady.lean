import Dec30NXCommonThree

/-! Uniform seeds having the required bounded derivatives. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Common

theorem image_reduce {n m d : ℤ} {Y : Eis} (e : Image m n Y) (i : d∣m) : Image d n Y := by
  obtain ⟨A,B,C,r⟩ := e
  exact ⟨A,B,C,r.of_dvd i⟩

theorem ready {n : ℤ} (ad : Positive n) (p : ℕ) [hp : Fact p.Prime]
    (k : ℕ) (b : k≠0) : Ready n p k := by
  obtain ⟨x,z,A,B,C,s,t,e,g⟩ := positive ad p (k+4) (by omega)
  have d := dvd_pow_self (p:ℤ) (by omega : k+4≠0)
  have f : z^3 ≡ n-(line x).norm [ZMOD (p:ℤ)^(k+4)] := by
    simpa using e.sub_right (line x).norm
  have l := pow_dvd_pow (p:ℤ) (by omega : k≤k+4)
  have j : Image ((p:ℤ)^k) n (line x) := ⟨A,B,C,g.of_dvd l⟩
  by_cases h : (p:ℤ)^4∣1-2*x
  · by_cases q : (p:ℤ)∣3
    · have w : p=3 := by
        have u : p∣3 := by exact_mod_cast q
        exact (Nat.dvd_prime Nat.prime_three).mp u |>.resolve_left hp.out.ne_one
      subst p
      have r : (9:ℤ)∣((3:ℕ):ℤ)^(k+4) := pow_dvd_pow (3:ℤ) (by omega : 2≤k+4)
      exact ready_three ad h (e.of_dvd r) b j
    exact ready_away q h (f.of_dvd d) b j
  exact ⟨x,z,s p hp.out d,t p hp.out d,h,f.of_dvd l,j⟩

#print axioms ready

end Common

end ThreeCubesResearch.NX
