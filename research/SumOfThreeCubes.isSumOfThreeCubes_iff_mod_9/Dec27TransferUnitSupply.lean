import Dec27TransferUnitPatch

/-! Any prescribed unit at a good modulus occurs on primitive factors arbitrarily far out. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

variable {P M m : ℕ} {b : ℤ} {U : Eis}

theorem unit_supply (r : Range b P M) (g : Good b P m) (cu : IsCoprime (m:ℤ) U.norm)
    (L : ℕ) : ∃ V : Eis, Good b L V.norm ∧ Primitive V ∧ Rel M V 1 ∧ Rel m V U := by
  have mp : 0<m := by exact_mod_cast g.pos
  obtain ⟨A,J,_,dv,r₀⟩ := enlarge r.ne P (M*m) (Nat.mul_pos r.pos mp)
  obtain ⟨B,_,hs⟩ := stable r₀
  obtain ⟨Q,N,bq,jn,r'⟩ := enlarge r.ne B J r₀.pos
  have dj := dvd_trans (dvd_mul_right M m) dv
  have dm := dvd_trans (dvd_mul_left m M) dv
  have dn := dvd_trans dj jn
  have mn := dvd_trans dm jn
  obtain ⟨W,hw,hf,e⟩ := unit_patch g cu Q N
  have wm : Rel m W U := by
    refine rel_combine mp mn ?_ r'.pos
    intro p hp dp
    have le := (r'.primes hp).mp (by exact_mod_cast dp.trans mn)
    simpa only [if_pos dp] using e p hp le
  have wM : Rel M W 1 := by
    refine rel_combine r.pos dn ?_ r'.pos
    intro p hp dp
    have le := (r'.primes hp).mp (by exact_mod_cast dp.trans dn)
    have lt := (r.primes hp).mp (by exact_mod_cast dp)
    have nd : ¬p∣m := by exact_mod_cast g.free p hp lt
    simpa only [if_neg nd] using e p hp le
  obtain ⟨T,ht,v⟩ := hw.lift r' hf
  obtain ⟨V,hv,pv,ev⟩ := hs T (ht.weaken bq) L
  have eq := ev.trans (v.of_dvd (by exact_mod_cast jn : (J:ℤ)∣N))
  exact ⟨V,hv,pv,(eq.of_dvd (by exact_mod_cast dj)).trans wM,
    (eq.of_dvd (by exact_mod_cast dm)).trans wm⟩

#print axioms unit_supply

end ThreeCubesResearch.ResidualTransfer
