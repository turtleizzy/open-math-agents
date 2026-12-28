import Dec27CRTargetGuardLocal

/-! Excluding every small prime from the cubic residual and every odd
small prime from the square, throughout one integral quadratic family. -/
namespace ThreeCubesResearch.CRSplit.Full
open Whole

variable {b : ℤ}

theorem guarded_progression (hb : b≠0) (M : ℕ) :
    ∃ A B C : ℤ, 0<A ∧ ∀ i : ℤ,
      let k := A*i^2+B*i+C
      TargetRow b 1 1 0 0 M k ∧
      ∀ p : ℕ, p.Prime → 2<p → p≤M → ¬(p:ℤ)∣(k^4+8*b*k)^3-b*(4*(k^3-b))^3 := by
  have f : Plan b 1 := ⟨hb,by decide,fun _ pp d => (pp.not_dvd_one d).elim,by simp⟩
  obtain ⟨h,H,K,B,C,D,t,z,g,hz⟩ := guard_frame f
  let N := max M (bound b 1)
  let Q (p : ℕ) (r : ℤ) := Guard b p (val D t z r)
  obtain ⟨x,P,_,hP,hall⟩ := g.c.progression N (fun _ => True) Q
    (fun _ _ _ _ _ a hd => (a.cubic hd).elim) (fun _ pp _ _ => g.guard_local hz pp)
  have hD := g.c.positive
  refine ⟨3*D*P^2,6*P*(t+D*x),val D t z x,by positivity,?_⟩
  intro i
  rw [show 3*D*P^2*i^2+6*P*(t+D*x)*i+val D t z x=val D t z (x+P*i) by unfold val;ring]
  let r := x+P*i
  let Y := val D t z r
  obtain ⟨hh,hp⟩ := hall i
  have guard (p : ℕ) (pp : p.Prime) (pl : p≤N) : Guard b p Y := hh p pp pl trivial
  have ht (p : ℕ) (pp : p.Prime) (hm : Mark b 1 p) : BaseMark b 1 p Y 0 := by
    have pl : p≤N := by
      apply le_trans _ (le_max_right _ _)
      rcases hm with eq|eq|⟨_,pb⟩|pd
      · unfold bound;omega
      · unfold bound;omega
      · exact bound_b f pb
      exact (pp.not_dvd_one pd).elim
    exact (guard p pp pl).marked hm

  have cr := (g.move r).c
  have kh : K ≡ h [ZMOD 3] := by
    simpa using (g.ratio.of_dvd (mod_three b 1)).trans (g.c.s.hmod.mul_left h)
  have he : Y ≡ b+1 [ZMOD 3] := cr.mod_z.trans (kh.trans g.f.three)
  have cp : IsCoprime Y b := by
    apply coprime_of_prime
    intro p pp py pb
    have pl : p≤N := (bound_b f pb).trans (le_max_right _ _)
    exact (guard p pp pl).cubic (dvd_sub (dvd_pow py (by decide)) pb)
  refine ⟨⟨he,parity cr.parity,cr.four,cp,?_,
    (ht 7 (by decide) (Or.inr (Or.inl rfl))).seven rfl,
    (ht 3 Nat.prime_three (Or.inl rfl)).nine rfl,by simp [Int.ModEq],by simp [Int.ModEq],?_⟩,?_⟩
  · intro p pp gt pb
    exact (ht p pp (Or.inr (Or.inr (Or.inl ⟨gt,pb⟩)))).level gt pb
  · intro p pp hd
    refine ⟨(hp p pp hd).1,Or.inl ?_⟩
    by_contra! hl
    exact (guard p pp (hl.trans (le_max_left _ _))).cubic hd
  intro p pp gt hl hd
  apply (guard p pp (hl.trans (le_max_left _ _))).mult gt
  apply (Nat.prime_iff_prime_int.mp pp).dvd_of_dvd_pow (n:=2)
  rw [show (sextic b Y)^2=(Y^4+8*b*Y)^3-b*(4*(Y^3-b))^3 by unfold sextic;ring]
  exact hd

#print axioms guarded_progression
end ThreeCubesResearch.CRSplit.Full
