import Dec27CRSplitLift

/-! Renew the seed so that chosen cubic roots avoid the branch locus. -/

namespace ThreeCubesResearch.CRSplit
open Polynomial

variable {m H K B c₀ D t z a : ℤ} {p : ℕ}

def Good (m K : ℤ) (p : ℕ) (a : ℤ) : Prop :=
  (m:ZMod p)^2*(K:ZMod p)^3-3≠0 ∧
  (K:ZMod p)^2-2*K*a-2*(a:ZMod p)^2≠0

private theorem seven : ∀ x y : ZMod 7, y≠0 → x^2-2*x*y-2*y^2≠0 := by decide +kernel

theorem Chart.good_value (c : Chart m H K B c₀ D t z)
    (hp : p.Prime) (hs : p%3=1) (ha : (p:ℤ)∣m^2*a^3-3) :
    ∃ r : ℤ, Good m (val D t z r) p a := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨h2,h3⟩ := prime_two_three hp (split_gt hp hs)
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr ha
  push_cast at he
  have ne : (a:ZMod p) ≠ 0 := by intro e;simp [e,h3] at he
  by_cases small : p≤10
  · have h7 : p=7 := by interval_cases p <;> norm_num at *
    subst p
    obtain ⟨r,hr⟩ := c.large hp (by decide)
    refine ⟨r.val,?_,seven _ _ ne⟩
    simpa [val] using hr
  let f : (ZMod p)[X] := (C ((m:ZMod p)^2)*X^3-C 3)*
    (X^2-C 2*X*C (a:ZMod p)-C 2*C (a:ZMod p)^2)
  have nf : f≠0 := by
    intro e
    have h := congrArg (fun g : (ZMod p)[X] => g.eval 0) e
    simp [f,h2,h3,ne] at h
  have bd : f.natDegree≤5 := by unfold f;compute_degree!
  obtain ⟨r,hr⟩ := c.avoid hp (split_gt hp hs) f nf (by omega)
  refine ⟨r.val,?_⟩
  simpa [Good,f,val] using hr

theorem good_congr {x y : ℤ} (e : x ≡ y [ZMOD p]) (h : Good m y p a) :
    Good m x p a := by
  unfold Good at *
  rwa [(ZMod.intCast_eq_intCast_iff _ _ p).mpr e]

/-- Start a second progression with H equal to one and with all marked
primes away from both its denominator and the specified branch points. -/
theorem select_chart (hm : 0<m) (h3 : ¬3 ∣ m) (M : ℕ) (T : ℕ → Prop) (a : ℕ → ℤ)
    (h : ∀ p : ℕ, p.Prime → p≤M → T p → p%3=1 ∧ (p:ℤ)∣m^2*(a p)^3-3) :
    ∃ K B C D t z, Chart m 1 K B C D t z ∧
      ∀ p : ℕ, p.Prime → p≤M → T p → Good m K p (a p) := by
  obtain ⟨H,K,B,s⟩ := find_seed hm h3
  obtain ⟨C,D,t,z,c⟩ := s.make_chart
  let Q (p : ℕ) (r : ℤ) := Good m (val D t z r) p (a p)
  have hq (p : ℕ) (hp : p.Prime) (hl : p≤M) (ht : T p) :
      ∃ b : ℤ, ∃ k : ℕ, ∀ r : ℤ, r ≡ b [ZMOD (p:ℤ)^k] → Q p r := by
    obtain ⟨hs,ha⟩ := h p hp hl ht
    obtain ⟨b,hb⟩ := c.good_value hp hs ha
    exact ⟨b,1,fun r hr => good_congr (val_congr (by simpa using hr)) hb⟩
  obtain ⟨r,hr,good,sp⟩ := c.specialize h3 M T Q
    (fun p hp hl ht => (h p hp hl ht).1) hq 1
  let k := val D t z r
  have sg : Seed m 1 k (m^2*k^3-3) :=
    ⟨by decide,by change 1<k at hr;omega,lt_trans (by decide) (big_residual hm hr),by ring,
      Int.ModEq.refl _,(c.move r).mod_z h3,(c.move r).pair,
      ⟨1,0,by ring⟩,fun p hp d =>
        ((Nat.prime_iff_prime_int.mp hp).not_isUnit (isUnit_of_dvd_one d)).elim,
      fun p hp d => (sp p hp d).1⟩
  obtain ⟨c',d',t',z',h'⟩ := sg.make_chart
  exact ⟨k,_,c',d',t',z',h',good⟩

#print axioms Chart.good_value
#print axioms select_chart

end ThreeCubesResearch.CRSplit
