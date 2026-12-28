import Dec28MarkedMark
import Dec27TransferStable

/-! Fix the inner residue and obtain abundant factors inducing closure modulo the mark. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer

variable {n k C D t Y d β : ℤ} {P M : ℕ} {U : Vec ℤ} {T : Eis}
variable {u l F G' y m : ℤ} {Q : ℕ} {V : Vec ℤ}

theorem one_local (n C D m : ℤ) : Local n C D m 1 := by
  refine ⟨by simp,⟨1,0,by simp⟩,⟨0,by simp⟩,⟨0,?_,⟨1,0,by simp⟩⟩⟩
  rw [map_one]
  exact Int.modEq_iff_dvd.mpr (one_dvd _)

theorem SafeRow.down (h : SafeRow n Q k) (p : P≤Q) : SafeRow n P k := by
  have g := h.mark
  refine ⟨⟨g.three,g.parity,g.four,g.cop,g.level,g.seven,g.nine,g.base,g.residual,?_⟩,
    fun a pa gt le => h.odd a pa gt (le.trans p),h.big⟩
  intro a pa d
  obtain ⟨sp,v⟩ := g.support a pa d
  exact ⟨sp,v.imp_left (fun y => p.trans_lt y)⟩

theorem Seed.down (s : Seed n Q k C D U) (p : P≤Q) : Seed n P k C D U :=
  ⟨s.safe.down p,s.data,s.chart,s.re,s.lin,s.quad⟩

theorem initiate (r : Range n P M) (h : Level n) :
    ∃ Q : ℕ, P≤Q ∧ ∀ {k : ℤ}, SafeRow n Q k →
      ∃ (t : ℤ) (H : Eis), BaseResidue n P t ∧ Mark n M k t H ∧
        Abundant n M H ∧ ¬2∣difference H := by
  obtain ⟨R,pr,stable'⟩ := stable r
  obtain ⟨Q,N,rq,mn,j⟩ := enlarge r.ne R M r.pos
  have pq := pr.trans rq
  refine ⟨Q,pq,?_⟩
  intro k row
  obtain ⟨C,D,U,s⟩ := row.seed
  obtain ⟨β,b⟩ := base_residue j
  obtain ⟨a,g,_,path⟩ := s.draw j b (one_local ..)
  obtain ⟨e,Y,d,w⟩ := path 0
  have base := b.trans j (e.of_dvd (dvd_mul_left ..))
  have plain := w.plain s.data.anonzero
  have u := s.free_input j h base plain
  have ev := s.digits base w
  obtain ⟨H,good,fH⟩ := u.realize j ev
  have pn : 2≤Q := by have := j.seven;omega
  refine ⟨_,H,⟨base.parity,fun p pp gt hl => base.vanish p pp gt (hl.trans pq)⟩,
    (s.down pq).mark r plain ?_ (fH.of_dvd (by exact_mod_cast mn)),stable' H (good.weaken rq),
    odd_difference j u.residual (ev 2 Nat.prime_two pn) fH⟩
  exact fun p pp hl => u.residual p pp (hl.trans pq)

#print axioms initiate

end ThreeCubesResearch.CubicBalance
