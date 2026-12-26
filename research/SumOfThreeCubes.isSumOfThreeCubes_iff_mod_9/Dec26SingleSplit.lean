import Dec26InertRelations
import Dec26Image63Kernel

/-! With just one split prime in D, integrality at two forces the
denominator to avoid all inert primes that are noncubes at that split prime. -/
namespace ThreeCubesResearch.InertSymbol
open EisensteinResidual CubicJacobi CubicFrobenius DyadicNorm PrimeImage

theorem third_pair {a b : Eis} (ha : a^3=1) (hb : b^3=1) (na : a≠1) (nb : b≠1) :
    a*b=1 ∨ a*b^2=1 := by
  have he : (a-b)*(a+b+1)=0 := by
    linear_combination third ha na - third hb nb
  rcases mul_eq_zero.mp he with h|h
  · right
    rw [sub_eq_zero.mp h,←pow_succ',hb]
  · left
    linear_combination a*h - third ha na

variable {D : ℤ} {x y : ℚ} {p q : ℕ}

def Only (D : ℤ) (p : ℕ) : Prop :=
  ∀ r : ℕ, r.Prime → r%3=1 → (r:ℤ)∣D → r=p

theorem single (hd : TwoClass D) (odd : ¬2∣D) (eq : x^3+y^3=D)
    (unit : ¬2∣x.den) (one : Only D p) (iq : Inert q)
    (active : (q:ℤ)∣(x.den:ℤ) ∨ Persists q D) : ∃ u : ZMod p, u^3=q := by
  obtain ⟨r,hr,sr,dr,nr⟩ := obstruction hd odd eq unit
  obtain rfl := one r hr sr dr
  let : Fact r.Prime := ⟨hr⟩
  let : Fact q.Prime := ⟨iq.1⟩
  have ne : r≠q := by have := iq.2;omega
  have n2 : r≠2 := by omega
  have i2 : (2:ZMod r)≠0 := by exact_mod_cast separated n2
  have nq := separated ne
  have dv : 3 ∣ Fintype.card (ZMod r)-1 := by rw [ZMod.card];omega
  obtain ⟨χ,ho⟩ := MulChar.exists_mulChar_orderOf (ZMod r) dv primitive_root
  have na : χ 2≠1 := by
    intro h
    obtain ⟨a,ha⟩ := (kernel_iff ho i2).mp h
    exact nr a ha
  apply (kernel_iff ho nq).mp
  by_contra nb
  have no (l : List ℕ) (aux : Attached l D x.den) (he : χ (2*(l.prod:ZMod r))=1)
      (h0 : (l.prod:ZMod r)≠0) : False := by
    obtain ⟨s,hs,ss,ds,ns⟩ := outside_span hd odd eq unit aux
    obtain rfl : s=r := one s hs ss ds
    obtain ⟨u,hu⟩ := (kernel_iff ho (mul_ne_zero i2 h0)).mp he
    exact ns u hu
  rcases third_pair (char_cube ho i2) (char_cube ho nq) na nb with h|h
  · exact no [q] (by intro z hz; obtain rfl : z=q := (by simpa using hz); exact ⟨iq,active⟩)
      (by simpa [map_mul] using h) (by simpa using nq)
  · exact no [q,q] (by intro z hz; obtain rfl : z=q := (by simpa using hz); exact ⟨iq,active⟩)
      (by simpa [map_mul,sq] using h) (by simpa using mul_ne_zero nq nq)

theorem avoids (hd : TwoClass D) (odd : ¬2∣D) (eq : x^3+y^3=D)
    (unit : ¬2∣x.den) (one : Only D p) (iq : Inert q)
    (bad : ∀ u : ZMod p, u^3≠q) : ¬q∣x.den := by
  intro h
  obtain ⟨u,hu⟩ := single hd odd eq unit one iq (Or.inl (Int.ofNat_dvd.mpr h))
  exact bad u hu

end ThreeCubesResearch.InertSymbol
