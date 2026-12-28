import Dec28SASupply
import Dec28SAMixedCRT

/-! Lift a split root to prescribe the second sextic at arbitrary precision. -/

namespace ThreeCubesResearch.CubicBalance.SkewAlgebra.Supply

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer CRSplit

variable {n k x y m R : ℤ} {p : ℕ}

theorem regular {F : Type*} [Field F] (h₂ : (2:F) ≠ 0) (h₃ : (3:F) ≠ 0)
    {n x : F} (hn : n≠0) (he : x^6+88*x^3*n-8*n^2=0) :
    6*x^2*(x^3+44*n)≠0 ∧ x^3+8*n≠0 ∧ x^3-n≠0 := by
  have u : (6:F)≠0 := by
    rw [show (6:F)=2*3 by ring]
    exact mul_ne_zero h₂ h₃
  have v : x≠0 := by
    intro e
    apply mul_ne_zero (pow_ne_zero 3 h₂) (pow_ne_zero 2 hn)
    linear_combination (x^5+88*x^2*n)*e-he
  have w : x^3+44*n≠0 := by
    intro e
    apply mul_ne_zero (mul_ne_zero (pow_ne_zero 3 h₂) (pow_ne_zero 5 h₃)) (pow_ne_zero 2 hn)
    linear_combination (x^3+44*n)*e-he
  refine ⟨mul_ne_zero (mul_ne_zero u (pow_ne_zero _ v)) w,?_,?_⟩
  · intro e
    apply mul_ne_zero (mul_ne_zero (pow_ne_zero 3 h₂) (pow_ne_zero 4 h₃)) (pow_ne_zero 2 hn)
    linear_combination (x^3+80*n)*e-he
  intro e
  apply mul_ne_zero (pow_ne_zero 4 h₃) (pow_ne_zero 2 hn)
  linear_combination he-(x^3+89*n)*e

theorem regular_mod (pp : p.Prime) (hs : p%3=1) (hn : ¬(p:ℤ) ∣ n)
    (h : (p:ℤ) ∣ Atwo n k) :
    IsCoprime (p:ℤ) (6*k^2*(k^3+44*n)) ∧ IsCoprime (p:ℤ) (k^3+8*n) ∧
      IsCoprime (p:ℤ) (k^3-n) := by
  let _ : Fact p.Prime := ⟨pp⟩
  obtain ⟨h₂,h₃⟩ := prime_two_three pp (split_gt pp hs)
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
  unfold Atwo at he
  push_cast at he
  obtain ⟨u,v,w⟩ := regular h₂ h₃ (cast_ne hn) he
  exact ⟨cp_cast pp (by simpa using u),cp_cast pp (by simpa using v),cp_cast pp (by simpa using w)⟩

theorem atwo_move (n : ℤ) (e : x ≡ y [ZMOD m]) : Atwo n x ≡ Atwo n y [ZMOD m] :=
  ((e.pow 6).add (((e.pow 3).mul_left 88).mul_right n)).sub_right _

theorem atwo_lift (pp : p.Prime) (hs : p%3=1) (hn : ¬(p:ℤ) ∣ n)
    (h : (p:ℤ) ∣ Atwo n k) (hr : (p:ℤ) ∣ R) (i : ℕ) :
    ∃ y : ℤ, (p:ℤ) ∣ Atwo n y ∧ Atwo n y ≡ R [ZMOD (p:ℤ)^i] := by
  obtain ⟨y,hy,hd⟩ := CRSplit.lift_root (fun u => Atwo n u-R) (fun u => 6*u^2*(u^3+44*n))
    (fun u v => ⟨15*u^4+20*u^3*v+15*u^2*v^2+6*u*v^3+v^4+88*n*(3*u+v),
      by unfold Atwo;ring⟩) (dvd_sub h hr)
    (fun x e => (regular_mod pp hs hn ((atwo_move n e).dvd_iff.mpr h)).1) i
  exact ⟨y,(atwo_move n hy).dvd_iff.mpr h,
    Int.ModEq.symm (Int.modEq_iff_dvd.mpr (dvd_trans (pow_dvd_pow _ (by omega)) hd))⟩

structure Source (n : ℤ) (p : ℕ) : Prop where
  nz : n ≠ 0
  prime : p.Prime
  split : p%3=1
  good : ¬(p:ℤ) ∣ n
  avoid : p.Coprime (42*n.natAbs)
  root : ∃ k : ℤ, (p:ℤ) ∣ Atwo n k

theorem source (hn : n ≠ 0) (B : ℕ) : ∃ p : ℕ, B < p ∧ Source n p := by
  obtain ⟨p,pp,hp,hs,hr⟩ := prime_supply n (max B (42*n.natAbs))
  obtain ⟨hl,hh⟩ := max_lt_iff.mp hp
  have nc : p.Coprime (42*n.natAbs) :=
    pp.coprime_iff_not_dvd.mpr (fun h => hh.not_ge (Nat.le_of_dvd (by positivity) h))
  exact ⟨p,hl,hn,pp,hs,avoid hn (by omega),nc,hr⟩

theorem Source.support (s : Source n p) (j : ℕ) : Split ((p:ℤ)^j) := by
  intro q qp hq
  have d : q ∣ p := by exact_mod_cast (Nat.prime_iff_prime_int.mp qp).dvd_of_dvd_pow hq
  exact (Nat.prime_dvd_prime_iff_eq qp s.prime).mp d ▸ s.split

theorem Source.prescribe (s : Source n p) (hr : (p:ℤ) ∣ R) (i : ℕ) :
    ∃ y : ℤ, Full.Prescription n 1 (p^i) y ∧ Atwo n y ≡ R [ZMOD (p:ℤ)^i] := by
  obtain ⟨k,hk⟩ := s.root
  obtain ⟨y,hy,he⟩ := atwo_lift s.prime s.split s.good hk hr i
  obtain ⟨_,hl,hq⟩ := regular_mod s.prime s.split s.good hy
  refine ⟨y,⟨pow_pos s.prime.pos _,?_,?_,?_,?_⟩,he⟩
  · rw [Nat.cast_pow]
    exact s.support i
  · rw [mul_one]
    exact s.avoid.pow_left _
  · rw [Nat.cast_pow]
    exact hl.pow_left
  rw [Nat.cast_pow]
  exact hq.pow_left

#print axioms regular_mod
#print axioms atwo_lift
#print axioms source
#print axioms Source.prescribe

end ThreeCubesResearch.CubicBalance.SkewAlgebra.Supply
