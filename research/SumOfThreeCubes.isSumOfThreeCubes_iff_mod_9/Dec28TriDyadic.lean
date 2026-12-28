import Dec28TriBase

/-! A power of two may be included as a fourth divisor. -/
namespace ThreeCubesResearch.ThreeNorms

open Compress

variable {a b c x y z n r : ℤ} {k : ℕ}

theorem dyadic_cp (h : ¬(2:ℤ)∣Q x y) : IsCoprime ((2:ℤ)^k) (Q x y) := by
  apply IsCoprime.pow_left
  apply CRSplit.coprime_of_prime
  intro p hp d
  have : p=2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (by exact_mod_cast d)
  subst p
  exact h

theorem expand (pr : Primitive x y z) (ax : a∣Q x y) (byz : b∣Q y z) (cz : c∣Q z x)
    (da : a∣r) (db : b∣r) (dc : c∣r) (e : 2^k∣r) :
    2^k*(a*b*c)∣r^2 := by
  have h := apart pr
  have g : Apart a b c := fun p hp u v w =>
    h p hp (dvd_trans u ax) (dvd_trans v byz) (dvd_trans w cz)
  by_cases pb : (2:ℤ)∣Q y z
  · have yz := dyadic pb
    have pa : ¬(2:ℤ)∣Q x y := fun u => pr 2 Nat.prime_two (dyadic u).1 yz.1 yz.2
    have pc : ¬(2:ℤ)∣Q z x := fun u => pr 2 Nat.prime_two (dyadic u).2 yz.1 yz.2
    rw [mul_comm a b]
    exact expand_one (fun p hp u v w => g p hp v u w)
      ((dyadic_cp pa).of_isCoprime_of_dvd_right ax) ((dyadic_cp pc).of_isCoprime_of_dvd_right cz)
      db da dc e
  by_cases pc : (2:ℤ)∣Q z x
  · have zx := dyadic pc
    have pa : ¬(2:ℤ)∣Q x y := fun u => pr 2 Nat.prime_two zx.2 (dyadic u).2 zx.1
    rw [show a*b*c=c*a*b by ring]
    exact expand_one (fun p hp u v w => g p hp v w u)
      ((dyadic_cp pa).of_isCoprime_of_dvd_right ax) ((dyadic_cp pb).of_isCoprime_of_dvd_right byz)
      dc da db e
  exact expand_one g ((dyadic_cp pb).of_isCoprime_of_dvd_right byz)
    ((dyadic_cp pc).of_isCoprime_of_dvd_right cz) da db dc e

theorem Tests.dyadic (h : Tests n x y z) (pr : Primitive x y z)
    (dm : 2^k∣R n x y z) : 2^k*W x y z∣R n x y z ^ 2 := by
  obtain ⟨u,v,w⟩ := iff_error.mp h
  exact expand pr (dvd_refl _) (dvd_refl _) (dvd_refl _) u v w dm

#print axioms expand
#print axioms Tests.dyadic

end ThreeCubesResearch.ThreeNorms
