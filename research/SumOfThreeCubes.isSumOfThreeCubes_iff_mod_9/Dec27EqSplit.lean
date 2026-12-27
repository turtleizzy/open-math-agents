import Dec27EqMove
import Dec27CRSplitPrime

/-! Solving the common quadratic test modulo all split integers. -/
namespace ThreeCubesResearch.EqualTests
open Matrix Dec26GCMatrix

open CRSplit

variable {a b c m x y : ℤ}

theorem test_mod (h : x ≡ y [ZMOD m]) :
    test a b x ≡ test a b y [ZMOD m] :=
  (((h.pow 2).mul_left a).add (h.mul_left b)).add_right 1

theorem sign_choice {p : ℕ} (hp : p.Prime)
    (hs : Split p) (hc : IsCoprime (p:ℤ) c) {j : ℤ}
    (hj : j^2 ≡ -3 [ZMOD p]) :
    IsCoprime (p:ℤ) (b+c*j) ∨ IsCoprime (p:ℤ) (b+c*(-j)) := by
  have cp (x : ℤ) (h : ¬IsCoprime (p:ℤ) x) : (p:ℤ) ∣ x := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,hp.coprime_iff_not_dvd,
      not_not] at h
    exact Int.natAbs_dvd_natAbs.mp (by simpa using h)
  by_contra! h
  have d : (p:ℤ) ∣ 2*c*j := by
    rw [show 2*c*j=(b+c*j)-(b+c*(-j)) by ring]
    exact dvd_sub (cp _ h.1) (cp _ h.2)
  have e := (hs.two.mul_right hc).dvd_of_dvd_mul_left d
  have t : (p:ℤ) ∣ 3 := by
    have := hj.symm.trans ((Int.modEq_zero_iff_dvd.mpr e).pow 2)
    simpa [Int.modEq_zero_iff_dvd] using this
  have sp := hs p hp (dvd_refl _)
  have pt := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
    (show p ∣ 3 by exact_mod_cast t)
  omega

theorem test_root (e : 4*a-b^2=3*c^2) (hs : Split m) {j : ℤ}
    (hj : j^2 ≡ -3 [ZMOD m]) (u : IsCoprime m (b+c*j)) :
    ∃ h : ℤ, test a b h ≡ 0 [ZMOD m] := by
  obtain ⟨r,s,rs⟩ := u
  let h := -2*s
  have v : (2+(b+c*j)*h)=m*(2*r) := by unfold h;linear_combination -2*rs
  obtain ⟨z,hz⟩ := hj.symm.dvd
  refine ⟨h,Int.modEq_zero_iff_dvd.mpr ?_⟩
  have cp : IsCoprime m 4 := hs.two.mul_right hs.two
  apply cp.dvd_of_dvd_mul_left
  refine ⟨2*r*(2+(b-c*j)*h)+c^2*h^2*z,?_⟩
  unfold test
  linear_combination (2+(b-c*j)*h)*v + h^2*e + c^2*h^2*hz

theorem test_split (e : 4*a-b^2=3*c^2) {N : ℕ} (hn : N≠0)
    (hs : Split N) (hc : IsCoprime (N:ℤ) c) :
    ∃ h : ℤ, test a b h ≡ 0 [ZMOD N] := by
  induction N using Nat.recOnPosPrimePosCoprime with
  | zero => contradiction
  | one => exact ⟨0,by simp [Int.modEq_zero_iff_dvd]⟩
  | coprime x y hx hy cp ihx ihy =>
    rw [Nat.cast_mul] at hs hc ⊢
    obtain ⟨l,hl⟩ := ihx (by omega) (fun p hp d => hs p hp (dvd_mul_of_dvd_left d _))
      (hc.of_isCoprime_of_dvd_left (dvd_mul_right _ _))
    obtain ⟨r,hr⟩ := ihy (by omega) (fun p hp d => hs p hp (dvd_mul_of_dvd_right d _))
      (hc.of_isCoprime_of_dvd_left (dvd_mul_left _ _))
    obtain ⟨j,hlj,hrj⟩ := NormLift.crt cp.isCoprime l r
    exact ⟨j,NormLift.combine cp.isCoprime ((test_mod hlj.symm).trans hl)
      ((test_mod hrj.symm).trans hr)⟩
  | prime_pow p k hp hk =>
    rw [Nat.cast_pow] at hs hc ⊢
    have dp := dvd_pow_self (p:ℤ) hk.ne'
    obtain ⟨j,hj⟩ := hs.sqrt
    rcases sign_choice (b:=b) hp (fun q hq d => hs q hq (dvd_trans d dp))
        (hc.of_isCoprime_of_dvd_left dp) (hj.of_dvd dp) with h|h
    · exact test_root e hs hj h.pow_left
    · exact test_root e hs (j:=-j) (by rw [neg_sq];exact hj) h.pow_left

#print axioms sign_choice
#print axioms test_root
#print axioms test_split

end ThreeCubesResearch.EqualTests
