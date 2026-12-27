import Dec27MarkedCRT

/-! Choose signs independently in prime powers to control the derivative. -/
namespace ThreeCubesResearch.MarkedShift
open GUCone.Approx

def Der (g b l d : ℤ) := 18*b*(l*b-2*d*b^2+3*g*d^2)

variable {m p g b l d e r : ℤ}

private theorem comparable (hp : Prime p) (k : ℕ) (x y : ℤ) :
    (∃ r : ℤ, r*x ≡ y [ZMOD p^k]) ∨ ∃ r : ℤ, r*y ≡ x [ZMOD p^k] := by
  induction k generalizing x y with
  | zero => exact .inl ⟨0,Int.modEq_iff_dvd.mpr (by simp)⟩
  | succ k ih =>
    by_cases hx : p∣x
    · by_cases hy : p∣y
      · obtain ⟨a,rfl⟩ := hx
        obtain ⟨c,rfl⟩ := hy
        rcases ih a c with ⟨t,ht⟩|⟨t,ht⟩
        · left
          refine ⟨t,Int.modEq_iff_dvd.mpr ?_⟩
          rw [pow_succ',show p*c-t*(p*a)=p*(c-t*a) by ring]
          exact mul_dvd_mul_left _ ht.dvd
        · right
          refine ⟨t,Int.modEq_iff_dvd.mpr ?_⟩
          rw [pow_succ',show p*a-t*(p*c)=p*(a-t*c) by ring]
          exact mul_dvd_mul_left _ ht.dvd
      obtain ⟨t,ht⟩ := solve_linear (m:=p^(k+1)) (hp.coprime_iff_not_dvd.mpr hy).pow_left x
      exact Or.inr ⟨t,Int.modEq_iff_dvd.mpr ht⟩
    obtain ⟨t,ht⟩ := solve_linear (m:=p^(k+1)) (hp.coprime_iff_not_dvd.mpr hx).pow_left y
    exact Or.inl ⟨t,Int.modEq_iff_dvd.mpr ht⟩

theorem der_congr (h : d ≡ e [ZMOD m]) : Der g b l d ≡ Der g b l e [ZMOD m] :=
  (((Int.ModEq.refl (l*b)).sub ((h.mul_left 2).mul_right (b^2))).add
    ((h.pow 2).mul_left (3*g))).mul_left (18*b)

private def Signs (m g b l d : ℤ) : Prop :=
  ∃ e r : ℤ, e^2 ≡ d^2 [ZMOD m] ∧ r*Der g b l e ≡ Der g b l (-e) [ZMOD m]

private theorem signs_mul (h : IsCoprime m p) (hm : Signs m g b l d) (hp : Signs p g b l d) :
    Signs (m*p) g b l d := by
  obtain ⟨x,u,hx,hu⟩ := hm
  obtain ⟨y,v,hy,hv⟩ := hp
  obtain ⟨z,zx,zy⟩ := crt h x y
  obtain ⟨t,tu,tv⟩ := crt h u v
  exact ⟨z,t,Int.modEq_iff_dvd.mpr (h.mul_dvd ((zx.pow 2).trans hx).dvd ((zy.pow 2).trans hy).dvd),
    Int.modEq_iff_dvd.mpr (h.mul_dvd
      (((tu.mul (der_congr zx)).trans hu).trans (der_congr zx.neg).symm).dvd
      (((tv.mul (der_congr zy)).trans hv).trans (der_congr zy.neg).symm).dvd)⟩

private theorem signs_nat (q : ℕ) (g b l d : ℤ) : 0 < q → Signs q g b l d := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k hp =>
    intro _
    rw [Nat.cast_pow]
    rcases comparable (Nat.prime_iff_prime_int.mp hp) k (Der g b l d) (Der g b l (-d)) with
      ⟨t,ht⟩|⟨t,ht⟩
    · exact ⟨d,t,Int.ModEq.refl _,ht⟩
    exact ⟨-d,t,by rw [neg_sq],by rw [neg_neg];exact ht⟩
  | coprime x y hx hy hxy ix iy =>
    intro _
    rw [Nat.cast_mul]
    exact signs_mul (Int.isCoprime_iff_nat_coprime.mpr (by simpa using hxy))
      (ix (by omega)) (iy (by omega))

theorem signs (hm : 0 < m) (g b l d : ℤ) :
    ∃ e r : ℤ, e^2 ≡ d^2 [ZMOD m] ∧ r*Der g b l e ≡ Der g b l (-e) [ZMOD m] := by
  change Signs m g b l d
  simpa only [show (m.toNat:ℤ)=m by omega] using signs_nat m.toNat g b l d (by omega)


def smoothBound : ℤ := 288*6^4

theorem derivative_bound (hg : IsCoprime m g) (hb : ∃ s : ℤ, s*b ≡ 6 [ZMOD m])
    (hc : l^2 ≡ 4*g+9*d^2*b^2 [ZMOD m])
    (hr : r*Der g b l d ≡ Der g b l (-d) [ZMOD m]) :
    ∃ w : ℤ, w*Der g b l d ≡ smoothBound [ZMOD m] := by
  obtain ⟨s,hs⟩ := hb
  obtain ⟨i,hi⟩ := solve_linear hg 1
  have hi' : i*g ≡ 1 [ZMOD m] := Int.modEq_iff_dvd.mpr hi
  let K := l*(3*g*d-2*b^2)+9*d*b^3
  let U := 4*l*b^2-K*(r-1)
  have e : U*Der g b l d ≡ 288*g*b^4 [ZMOD m] := by
    obtain ⟨u,hu⟩ := hc.dvd
    obtain ⟨v,hv⟩ := hr.dvd
    apply Int.modEq_iff_dvd.mpr
    refine ⟨72*b^4*u-K*v,?_⟩
    unfold U K
    unfold Der at hv ⊢
    linear_combination 72*b^4*hu - (l*(3*g*d-2*b^2)+9*d*b^3)*hv
  refine ⟨i*s^4*U,?_⟩
  rw [mul_assoc]
  apply (e.mul_left (i*s^4)).trans
  rw [show i*s^4*(288*g*b^4) = 288*((i*g)*(s*b)^4) by ring]
  simpa only [one_mul,smoothBound] using (hi'.mul (hs.pow 4)).mul_left 288

#print axioms derivative_bound
#print axioms signs
end ThreeCubesResearch.MarkedShift
