import Dec27MxInert

/-! Cube roots at the two primes used in the inverse orbits. -/

namespace ThreeCubesResearch.ID
open GUCone.Approx
variable {n : ℤ} {p q : ℕ}

def RootBase (n : ℤ) (p : ℕ) : Prop :=
  ∀ i : ℕ, ∃ x : ℤ, x^3 ≡ n [ZMOD (p:ℤ)^i]

theorem RootBase.of_inert (hp : p.Prime) (h3 : p%3=2) (hn : ¬ (p:ℤ) ∣ n) :
    RootBase n p := by
  have h3' : IsCoprime (p:ℤ) 3 := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,hp.coprime_iff_not_dvd]
    intro h
    have := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp h
    omega
  have lift (i : ℕ) : ∃ x : ℤ, x^3 ≡ n [ZMOD (p:ℤ)^(i+1)] := by
    induction i with
    | zero =>
      have hi : Inert (p:ℤ) := ⟨by simpa using hp,by simpa using h3⟩
      simpa using hi.cube n
    | succ i ih =>
      obtain ⟨x,hx⟩ := ih
      have hpx : IsCoprime (p:ℤ) x := by
        rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,hp.coprime_iff_not_dvd]
        intro hd
        have hx' : (p:ℤ) ∣ x := Int.natAbs_dvd_natAbs.mp (by simpa using hd)
        have hs : (p:ℤ) ∣ n-x^3 := dvd_trans (dvd_pow_self _ (by omega : i+1≠0)) hx.dvd
        exact hn ((dvd_sub_left (dvd_pow hx' (by decide : 3≠0))).mp hs)
      obtain ⟨u,hu⟩ := inverse_mod (h3'.mul_right
        (hpx.pow_right : IsCoprime (p:ℤ) (x^2)))
      obtain ⟨w,hw⟩ := hx.dvd
      obtain ⟨v,hv⟩ := hu.dvd
      let t := u*w
      let P := (p:ℤ)^(i+1)
      refine ⟨x+t*P,Int.modEq_iff_dvd.mpr
        ⟨w*v-(p:ℤ)^i*(3*x*t^2+t^3*P),?_⟩⟩
      unfold P t
      rw [pow_succ (p:ℤ) (i+1),pow_succ (p:ℤ) i] at *
      linear_combination hw+(p:ℤ)^i*p*w*hv
  intro i
  obtain ⟨x,hx⟩ := lift i
  exact ⟨x,hx.of_dvd (pow_dvd_pow _ (Nat.le_succ i))⟩

theorem RootBase.combine (hp : RootBase n p) (hq : RootBase n q) (hc : p.Coprime q)
    (i j : ℕ) : ∃ x : ℤ, x^3 ≡ n [ZMOD (p:ℤ)^i*q^j] := by
  have hc' : IsCoprime (p:ℤ) (q:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
    exact hc
  obtain ⟨x,hx⟩ := hp i
  obtain ⟨y,hy⟩ := hq j
  have hh := (hc'.pow : IsCoprime ((p:ℤ)^i) ((q:ℤ)^j))
  obtain ⟨z,h1,h2⟩ := crt hh x y
  exact ⟨z,(Int.modEq_and_modEq_iff_modEq_mul
    (Int.isCoprime_iff_nat_coprime.mp hh)).mp ⟨(h1.pow 3).trans hx,(h2.pow 3).trans hy⟩⟩

#print axioms RootBase.of_inert
end ThreeCubesResearch.ID
