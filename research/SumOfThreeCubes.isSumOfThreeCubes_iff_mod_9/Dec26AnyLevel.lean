import Dec26PrimaryChart

/-! The integer test on an arbitrary level with arbitrary denominator.
At split primes the argument must have norm prime to the tested prime.
There is no auxiliary condition at the other primes. -/
namespace ThreeCubesResearch.CubicPower
open EisensteinResidual QuadraticAlgebra TripleReciprocity CubicLocal

def normalized (a b : ℤ) := chart (a/(a.gcd b:ℤ)) (b/(a.gcd b:ℤ))

variable {a b n z t : ℤ} {C : Eis} {l : List ℕ}

theorem normalized_properties (h : a^3+b^3≠0) :
    Admissible (normalized a b) ∧
    ∃ L r : ℤ, r≠0 ∧ IsCoprime (normalized a b).norm L ∧
      r^3 * ((normalized a b).norm * L) = a^3+b^3 := by
  have hg : 0 < a.gcd b := by
    by_contra! bad
    obtain ⟨ha,hb⟩ := Int.gcd_eq_zero_iff.mp (by omega : a.gcd b=0)
    exact h (by rw [ha,hb];norm_num)
  let x := a/(a.gcd b:ℤ)
  let y := b/(a.gcd b:ℤ)
  have co : IsCoprime x y := Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_ediv_gcd_ediv_gcd hg)
  obtain ⟨ad,cp,e⟩ := chart_properties co
  refine ⟨ad,linear x y,(a.gcd b:ℤ),by positivity,cp,?_⟩
  change (a.gcd b:ℤ)^3 * ((chart x y).norm * linear x y) = _
  have ex : x*(a.gcd b:ℤ)=a := Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  have ey : y*(a.gcd b:ℤ)=b := Int.ediv_mul_cancel (Int.gcd_dvd_right _ _)
  rw [e,mul_add,mul_comm _ (x^3),mul_comm _ (y^3),←mul_pow,←mul_pow,ex,ey]

theorem all_denominators (ht : t≠0) (eq : a^3+b^3+z^3=n*t^3)
    (h : a^3+b^3≠0) (hl : ∀ q∈l, Nat.Prime q)
    (hn : (l.prod:ℤ)=n ∨ (l.prod:ℤ)= -n)
    (hs : ∀ q∈l, q%3=1 → ¬(q:ℤ)∣(normalized a b).norm) :
    3 ∣ total l (normalized a b) := by
  obtain ⟨ad,L,r,nr,cp,hr⟩ := normalized_properties h
  obtain ⟨g,u,v,hu,hv,co⟩ := remove_gcd ht z
  have hh : r^3*((normalized a b).norm * L)=(n*u^3-v^3)*g^3 := by
    rw [hu,hv] at eq
    rw [hr]
    linear_combination eq
  obtain ⟨d,w,dd,de⟩ := cancel_scales nr hh
  have nd : d≠0 := by
    intro d0
    apply h
    rw [←hr,de,d0,zero_mul,mul_zero]
  have reg : Regular l (normalized a b) := fun q hq =>
    ⟨hl q hq,fun dv => hs q hq (ad.split (hl q hq) dv) dv⟩
  apply zero_total reg
  apply RelativeNorm.reduce nd ad.conjugates ad.unit ad.primary cp de reg
  intro p hp hd hq
  have sp := ad.split hp hq
  exact ⟨sp,coefficient co hn p hp sp (dvd_trans hd dd)⟩

/-- An explicit necessary congruence involving just the two numerators
and the level. It applies even if 3 divides both chosen numerators. -/
theorem level_test (hn : n≠0) (ht : t≠0) (eq : a^3+b^3+z^3=n*t^3)
    (h : a^3+b^3≠0)
    (hs : ∀ q∈n.natAbs.primeFactorsList, q%3=1 → ¬(q:ℤ)∣(normalized a b).norm) :
    3 ∣ total n.natAbs.primeFactorsList (normalized a b) := by
  apply all_denominators ht eq h (fun q hq => Nat.prime_of_mem_primeFactorsList hq) _ hs
  rw [Nat.prod_primeFactorsList (Int.natAbs_ne_zero.mpr hn)]
  rcases Int.natAbs_eq n with h|h <;> omega

theorem nonsplit (hn : n≠0) (ht : t≠0) (eq : a^3+b^3+z^3=n*t^3)
    (h : a^3+b^3≠0)
    (hs : ∀ q∈n.natAbs.primeFactorsList, q%3≠1) :
    3 ∣ total n.natAbs.primeFactorsList (normalized a b) :=
  level_test hn ht eq h fun q hq h => (hs q hq h).elim

#print axioms level_test
#print axioms nonsplit
end ThreeCubesResearch.CubicPower
