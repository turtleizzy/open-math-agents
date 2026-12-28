import Dec28OrientPairs

/-! Unconditional simultaneous approximation at every admissible nonzero level. -/
namespace ThreeCubesResearch.ResidualTransfer

open EisensteinResidual QuadraticAlgebra

/-- One cofactor is selected before the new divisor m. Its companion
norm H can have fixed valuations at m independently of the requested
precision. After H is fixed, every primitive local pair and every
real direction are available at once. -/
theorem simultaneous_pairs {n : ℤ} (ne : n≠0)
    (hn : ¬ (n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) :
    ∃ s : ℤ, (s=1 ∨ s= -1) ∧ ∀ P M : ℕ, 0<M →
      ∃ (d : ℤ) (R : ℕ), 0<d ∧ P≤R ∧ ∀ m : ℕ, Good (s*n) R m →
        ∃ J : ℤ, ∀ (k : ℕ) (T L : ℤ), 1≤T →
          ∃ Y H : ℤ, L<Y ∧ Y^3-s*n=d*H ∧ FixedPart m J H ∧
            IsCoprime d H ∧ Good (s*n) P (Y^3-s*n) ∧ FullPairs M m k d T H := by
  obtain ⟨s,hs,h⟩ := orient hn
  refine ⟨s,hs,?_⟩
  intro P M hm
  obtain ⟨P',M',le,dv,r⟩ := enlarge (mul_ne_zero (show s≠0 by omega) ne) P M hm
  obtain ⟨d,R,Q,dp,pq,qr,w⟩ := choose_fans r h
  refine ⟨d,R,dp,le.trans (pq.trans qr),?_⟩
  intro m g
  obtain ⟨j,gj,mj,aj⟩ := w m g
  have jp : 0<j := by exact_mod_cast gj.pos
  refine ⟨(j:ℤ)^cycleBound M',?_⟩
  intro k T L ht
  obtain ⟨Y,H,hy,part,f⟩ := aj k T L ht
  have ff := f.reduce jp.ne' mj
  have pf := part.fixed jp mj
  obtain ⟨C,c,nc,_⟩ := ff 0 1 ⟨0,1,by ring⟩ 1
  exact ⟨Y,H,hy,by rw [←nc];exact c.eq,pf,by rw [←nc];exact c.coprime,
    c.input.residual.weaken (le.trans pq),
    ff.pairs pf.dvd ((g.weaken (pq.trans qr)).modulus r) dv⟩

#print axioms simultaneous_pairs

end ThreeCubesResearch.ResidualTransfer
