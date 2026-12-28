import Dec27CRTargetSupply
import Dec27CRSharp

/-! A wholly split cubic residual with disjoint, arbitrarily large
marked prime powers for the cubic and sextic, including control of
both cofactors. -/
namespace ThreeCubesResearch.CRSplit.Full

variable {b : ℤ} {d e : ℕ}

theorem SexticPlan.plan (g : SexticPlan b d e) (hb : b≠0) : Plan b e :=
  ⟨hb,g.pos,g.good,g.avoid.coprime_dvd_right (dvd_mul_right _ _)⟩

theorem SexticPlan.pow (g : SexticPlan b d e) (j : ℕ) : SexticPlan b d (e^j) :=
  ⟨pow_pos g.pos j,fun p pp dv => g.good p pp (pp.dvd_of_dvd_pow dv),
    g.avoid.pow_left _,fun p pp dv => g.four p pp (pp.dvd_of_dvd_pow dv)⟩

theorem SexticPlan.double (g : SexticPlan b d e) : SexticPlan b (d*d) e := by
  refine ⟨g.pos,g.good,?_,g.four⟩
  by_contra bad
  obtain ⟨p,pp,pe,h⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  have pd : p∣42*b.natAbs*d := by
    rcases pp.dvd_mul.mp h with h₁|h₁
    · exact dvd_mul_of_dvd_left h₁ _
    exact dvd_mul_of_dvd_right ((pp.dvd_mul.mp h₁).elim id id) _
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,pp,pe,pd⟩) g.avoid

theorem both_progression (f : Plan b d) (g : SexticPlan b d e)
    (u v : ℤ) (M : ℕ) :
    ∃ y : ℤ, Prescription b (d*d) (e*e) y ∧ ∃ A B C : ℤ, 0<A ∧ ∀ i : ℤ,
      let k := A*i^2+B*i+C
      TargetRow b (d*d) (e*e) y (d*u) M k ∧
      (∃ w : ℤ, k^3-b=d*w ∧ w ≡ u [ZMOD d]) ∧
      (∃ w : ℤ, sextic b k=e*w ∧ w ≡ v [ZMOD e]) := by
  have hr (p : ℕ) (pp : p.Prime) (pd : p∣d*d) : (p:ℤ)∣(d:ℤ)*u := by
    have dv : p∣d := (pp.dvd_mul.mp pd).elim id id
    exact dvd_mul_of_dvd_left (by exact_mod_cast dv) _
  obtain ⟨y,h,A,B,C,ap,hh⟩ := exact_sextic_progression f.double g.double hr v M
  refine ⟨y,h,A,B,C,ap,?_⟩
  intro i
  obtain ⟨row,sex⟩ := hh i
  have cub := row.residual
  rw [Nat.cast_mul] at cub
  obtain ⟨q,eq⟩ := cub.symm.dvd
  refine ⟨row,⟨u+d*q,?_,Int.ModEq.symm (Int.modEq_iff_dvd.mpr ⟨q,by ring⟩)⟩,sex⟩
  linear_combination eq

theorem fresh_powers (hb : b≠0) (M : ℕ) :
    ∃ p q : ℕ, M<p ∧ p<q ∧ p.Prime ∧ q.Prime ∧ p%12=1 ∧ q%12=1 ∧
      ∀ a c : ℕ, ∀ u v : ℤ, ∃ A B C : ℤ, 0<A ∧ ∀ i : ℤ,
        let k := A*i^2+B*i+C
        IsCoprime k b ∧
        (∀ r : ℕ, r.Prime → (r:ℤ)∣k^3-b → r%3=1 ∧ M<r) ∧
        (∃ w : ℤ, k^3-b=p^a*w ∧ w ≡ u [ZMOD (p:ℤ)^a]) ∧
        (∃ w : ℤ, sextic b k=q^c*w ∧ w ≡ v [ZMOD (q:ℤ)^c]) := by
  obtain ⟨p,mp,pp,hp⟩ := prime_supply hb (by decide : 0<1) M
  obtain ⟨q,pq,qp,hq⟩ := prime_supply hb pp.pos p
  have mod12 {d p : ℕ} (g : SexticPlan b d p) (pp : p.Prime) : p%12=1 := by
    have h := (g.good p pp (dvd_refl p)).1
    have := g.four p pp (dvd_refl p)
    omega
  refine ⟨p,q,mp,pq,pp,qp,mod12 hp pp,mod12 hq qp,?_⟩
  intro a c u v
  have qc := hq.pow c
  have hh : SexticPlan b (p^a) (q^c) := by
    refine ⟨qc.pos,qc.good,?_,qc.four⟩
    by_contra bad
    obtain ⟨r,rp,rd,h⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    have hr : r∣42*b.natAbs*p := by
      rcases rp.dvd_mul.mp h with h₁|h₁
      · exact dvd_mul_of_dvd_left h₁ _
      exact dvd_mul_of_dvd_right (rp.dvd_of_dvd_pow h₁) _
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨r,rp,rd,hr⟩) qc.avoid
  obtain ⟨y,_,A,B,C,ha,h⟩ := both_progression ((hp.pow a).plan hb) hh u v M
  refine ⟨A,B,C,ha,?_⟩
  intro i
  obtain ⟨row,hc,hs⟩ := h i
  refine ⟨row.cop,?_,by simpa using hc,by simpa using hs⟩
  intro r rp rd
  obtain ⟨rs,h₁|h₁⟩ := row.support r rp rd
  · exact ⟨rs,h₁⟩
  have d₁ : r∣p := rp.dvd_of_dvd_pow ((rp.dvd_mul.mp h₁).elim id id)
  have := (Nat.prime_dvd_prime_iff_eq rp pp).mp d₁
  exact ⟨rs,by omega⟩

#print axioms both_progression
#print axioms fresh_powers
end ThreeCubesResearch.CRSplit.Full
