import Dec27CRWholeResidual
import Dec27CRSplitAllocation

/-! Renew the seed so that chosen cubic roots avoid the branch locus. -/

namespace ThreeCubesResearch.CRSplit.Whole
open Polynomial

variable {m n H K B c₀ D t z a : ℤ} {p : ℕ}

def Good (m n K : ℤ) (p : ℕ) (a : ℤ) : Prop :=
  (m:ZMod p)^2*(K:ZMod p)^3-n≠0 ∧
  (K:ZMod p)^2-2*K*a-2*(a:ZMod p)^2≠0

private theorem seven : ∀ x y : ZMod 7, y≠0 → x^2-2*x*y-2*y^2≠0 := by decide +kernel

theorem Chart.good_value (c : Chart m n H K B c₀ D t z)
    (hp : p.Prime) (hs : p%3=1) (ha : (p:ℤ)∣m^2*a^3-n) (hn : ¬(p:ℤ)∣n) :
    ∃ r : ℤ, Good m n (val D t z r) p a := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨h2,_⟩ := prime_two_three hp (split_gt hp hs)
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr ha
  push_cast at he
  have nn := cast_ne hn
  have ne : (a:ZMod p) ≠ 0 := by intro e;simp [e,nn] at he
  by_cases small : p≤10
  · have h7 : p=7 := by interval_cases p <;> norm_num at *
    subst p
    obtain ⟨r,hr⟩ := c.large hp (by decide)
    refine ⟨r.val,?_,seven _ _ ne⟩
    simpa [val] using hr
  let f : (ZMod p)[X] := (C ((m:ZMod p)^2)*X^3-C (n:ZMod p))*
    (X^2-C 2*X*C (a:ZMod p)-C 2*C (a:ZMod p)^2)
  have nf : f≠0 := by
    intro e
    have h := congrArg (fun g : (ZMod p)[X] => g.eval 0) e
    simp [f,h2,nn,ne] at h
  have bd : f.natDegree≤5 := by unfold f;compute_degree!
  obtain ⟨r,hr⟩ := c.avoid hp (split_gt hp hs) f nf (by omega)
  refine ⟨r.val,?_⟩
  simpa [Good,f,val] using hr

theorem good_congr {x y : ℤ} (e : x ≡ y [ZMOD p]) (h : Good m n y p a) :
    Good m n x p a := by
  unfold Good at *
  rwa [(ZMod.intCast_eq_intCast_iff _ _ p).mpr e]

theorem Base.reset (f : Base m n) (hk : |n|+1<K) (ke : K%3=1)
    (sp : Split (m^2*K^3-n)) (cn : IsCoprime (m^2*K^3-n) n) :
    Seed m n 1 K (m^2*K^3-n) := by
  have hm := f.pos
  have hp : 1<K := by linarith [abs_nonneg n]
  have hg : K≤K^3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp.le) (show 0≤K*(K+1) by positivity)]
  have hc : 1≤m^2 := by nlinarith
  refine ⟨f,by decide,by omega,?_,by ring,Int.ModEq.refl _,ke,⟨1,0,by ring⟩,?_,?_,sp⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr hc) (show 0≤K^3 by positivity),le_abs_self n]
  · obtain ⟨x,y,e⟩ := cn
    exact ⟨x-y,y*m*K^2,by linear_combination e⟩
  · exact fun p hp d => ((Nat.prime_iff_prime_int.mp hp).not_isUnit (isUnit_of_dvd_one d)).elim

/-- Renew with H equal to one, also avoiding all primes of the level. -/
theorem Base.select_chart (f : Base m n) (M : ℕ) (T : ℕ → Prop) (a : ℕ → ℤ)
    (h : ∀ p : ℕ, p.Prime → p≤M → T p →
      p%3=1 ∧ ¬(p:ℤ)∣n ∧ (p:ℤ)∣m^2*(a p)^3-n) :
    ∃ K B C D t z, Chart m n 1 K B C D t z ∧
      ∀ p : ℕ, p.Prime → p≤M → T p → Good m n K p (a p) := by
  obtain ⟨H,K,B,s⟩ := f.find_seed
  obtain ⟨C,D,t,z,c⟩ := s.make_chart
  let N := max M n.natAbs
  let S (p : ℕ) := p≤M ∧ T p
  let Q (p : ℕ) (r : ℤ) := Good m n (val D t z r) p (a p)
  have hq (p : ℕ) (hp : p.Prime) (_ : p≤N) (ht : S p) :
      ∃ b : ℤ, ∃ k : ℕ, ∀ r : ℤ, r ≡ b [ZMOD (p:ℤ)^k] → Q p r := by
    obtain ⟨hs,hn,ha⟩ := h p hp ht.1 ht.2
    obtain ⟨b,hb⟩ := c.good_value hp hs ha hn
    exact ⟨b,1,fun r hr => good_congr (val_congr (by simpa using hr)) hb⟩
  obtain ⟨r,hr,good,sp⟩ := c.specialize N S Q
    (fun p hp _ ht => (h p hp ht.1 ht.2).1) hq (|n|+1)
  let k := val D t z r
  have cp : IsCoprime (m^2*k^3-n) n := by
    apply coprime_of_prime
    intro p hp d dn
    have ne := f.nz
    have hd : p∣n.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr dn
    have hl : p≤N := (Nat.le_of_dvd (by omega) hd).trans (le_max_right _ _)
    have ht := (sp p hp d).2.resolve_left (not_lt_of_ge hl)
    exact (h p hp ht.1 ht.2).2.1 dn
  obtain ⟨c',d',t',z',h'⟩ := (f.reset hr (c.move r).mod_z
    (fun p hp d => (sp p hp d).1) cp).make_chart
  exact ⟨k,_,c',d',t',z',h',fun p hp hl ht => good p hp (hl.trans (le_max_left _ _)) ⟨hl,ht⟩⟩

#print axioms Chart.good_value
#print axioms Base.select_chart

end ThreeCubesResearch.CRSplit.Whole
