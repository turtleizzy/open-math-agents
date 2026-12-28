import Dec27CRTargetCombine

/-! A quadratic family whose cube residual is wholly split.
One modulus constrains the base, another the cubic residual. -/
namespace ThreeCubesResearch.CRSplit.Full
open Whole

structure TargetRow (b : ℤ) (d e : ℕ) (y R : ℤ) (M : ℕ) (k : ℤ) : Prop where
  three : k ≡ b+1 [ZMOD 3]
  parity : k%2=1-b%2
  four : b%2=1 → 4∣k
  cop : IsCoprime k b
  level : ∀ p : ℕ, p.Prime → 3<p → (p:ℤ)∣b → k ≡ 4 [ZMOD p]
  seven : (k:ZMod 7)=base7 b
  nine : 9∣b → k ≡ 4*(1+b/3) [ZMOD 9]
  base : k ≡ y [ZMOD e]
  residual : k^3-b ≡ R [ZMOD d]
  support : ∀ p : ℕ, p.Prime → (p:ℤ)∣k^3-b → p%3=1 ∧ (p>M ∨ p∣d)

variable {b y R : ℤ} {d e : ℕ}

theorem target_progression (f : Plan b d) (q : Prescription b d e y)
    (pr : ∀ p : ℕ, p.Prime → p∣d → (p:ℤ)∣R) (M : ℕ) :
    ∃ A B C : ℤ, 0<A ∧ ∀ i : ℤ, TargetRow b d e y R M (A*i^2+B*i+C) := by
  obtain ⟨h,H,K,B,C,D,t,z,g,hz⟩ := q.frame f
  obtain ⟨x,P,_,hP,hall⟩ := g.target_combine q hz pr (max M b.natAbs)
  have hD := g.c.positive
  refine ⟨3*D*P^2,6*P*(t+D*x),val D t z x,by positivity,?_⟩
  intro i
  rw [show 3*D*P^2*i^2+6*P*(t+D*x)*i+val D t z x=val D t z (x+P*i) by unfold val;ring]
  let r := x+P*i
  let Y := val D t z r
  obtain ⟨ht,hit,hp⟩ := hall i

  have cr := (g.move r).c
  have kh : K ≡ h [ZMOD 3] := by
    simpa using (g.ratio.of_dvd (mod_three b d)).trans (g.c.s.hmod.mul_left h)
  have he : Y ≡ b+1 [ZMOD 3] := cr.mod_z.trans (kh.trans g.f.three)
  have cp : IsCoprime Y b := by
    apply coprime_of_prime
    intro p pp py pb
    have h₀ := hp p pp (dvd_sub (dvd_pow py (by decide)) pb)
    rcases h₀.2 with hl|pd
    · have ne := f.nz
      have hd : p∣b.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr pb
      have := Nat.le_of_dvd (by omega) hd
      omega
    · exact (f.good p pp pd).2.1 pb
  refine ⟨he,parity cr.parity,cr.four,cp,?_,
    (ht 7 (by decide) (Or.inr (Or.inl rfl))).seven rfl,
    (ht 3 Nat.prime_three (Or.inl rfl)).nine rfl,hit,?_,?_⟩
  · intro p pp gt pb
    exact (ht p pp (Or.inr (Or.inr (Or.inl ⟨gt,pb⟩)))).level gt pb
  · apply Int.modEq_iff_dvd.mpr
    exact assemble_d f.pos (fun p pp pd =>
      ((ht p pp (Or.inr (Or.inr (Or.inr pd)))).power pd).dvd)
  · intro p pp hd
    have a := hp p pp hd
    exact ⟨a.1,a.2.imp_left (fun gt => lt_of_le_of_lt (le_max_left _ _) gt)⟩

theorem plain_progression (hb : b≠0) (M : ℕ) :
    ∃ A B C : ℤ, 0<A ∧ ∀ i : ℤ, TargetRow b 1 1 0 0 M (A*i^2+B*i+C) := by
  have f : Plan b 1 := ⟨hb,by decide,fun _ pp d => (pp.not_dvd_one d).elim,by simp⟩
  exact target_progression f (Prescription.one b 1 0) (fun _ _ _ => dvd_zero _) M

#print axioms target_progression
#print axioms plain_progression
end ThreeCubesResearch.CRSplit.Full
