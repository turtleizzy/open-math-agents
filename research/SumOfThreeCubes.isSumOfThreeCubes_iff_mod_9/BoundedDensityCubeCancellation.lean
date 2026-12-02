import PositiveDensityCubeCancellation

/-! A counterexample forces positive lower harmonic density even with
polynomially bounded cofactor, bounded factor count, and a root of the same
fixed irreducible chart at every recorded prime. -/
noncomputable section
namespace ThreeCubesResearch.BoundedDensityCubeCancellation
open Finset Filter PrimeDenominatorForms SumOfThreeCubes DegreeOnePrimeEuler
  SquarefreeMertensBlocks HarmonicCubeCancellation CubicHarmonicObstructionCover
  CubicHarmonicRoughRows SquarefreeBonferroni
open scoped Classical Topology

def BoundedFailure (n : ℤ) (p : ℕ) : Prop :=
  p.Prime ∧ 3<p ∧ n.natAbs<p ∧ ∃q:ℕ,0<q ∧ Squarefree q ∧ q<p^24001 ∧
    q.primeFactors.card≤24001 ∧ q.Coprime p ∧ q.Coprime n.natAbs ∧
    (∀l:ℕ,l.Prime → l∣q → l<p) ∧
    IsSumOfThreeCubes (((p:ℤ)*q)^3*n) ∧ ¬IsSumOfThreeCubes ((q:ℤ)^3*n)

theorem obstruction (n : ℤ) (adm : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]))
    (unrep : ¬IsSumOfThreeCubes n) :
    ∃a b c d:ℤ,a≠0 ∧ IsCoprime a d ∧ Irreducible (polynomial a b c d) ∧
      ∃c₀:ℝ,0<c₀ ∧ ∀ᶠ X : ℕ in atTop,c₀*Real.log (Real.log X)≤
        exceptionalMass (fun p => HasRoot a b c d p ∧ BoundedFailure n p) X := by
  obtain ⟨a,b,c,d,ha,hc,irr,repr⟩ := of_admissible adm unrep
  let K := max (max 3 n.natAbs) a.natAbs
  refine ⟨a,b,c,d,ha,hc,irr,?_⟩
  apply CubicHarmonicBlockingDensity.restricted_density classical_mertens a b c d ha hc irr
    (fun p => HasRoot a b c d p ∧ BoundedFailure n p) K
  intro Y z KY yp height cp nz sq rough
  let f := val a b c d z
  let D := f.natAbs
  have pos : 0<D := Int.natAbs_pos.mpr nz
  have rr : IsSumOfThreeCubes ((D:ℤ)^3*n) := by
    have h := repr z.1 z.2
    change IsSumOfThreeCubes (f^3*n) at h
    change IsSumOfThreeCubes ((f.natAbs:ℤ)^3*n)
    rw [Int.natCast_natAbs];rcases abs_choice f with e|e
    · rw [e];exact h
    · rw [e];obtain ⟨x,y,z,eq⟩ := h;exact ⟨-x,-y,-z,by linear_combination -eq⟩
  have big (p : ℕ) (pp : p.Prime) (pd : p∣D) : Y<p := by
    by_contra! le
    exact rough p ((mem_pool p Y).mpr ⟨pp,le⟩) (Int.natCast_dvd.mpr pd)
  obtain ⟨p,q,dv,pp,l₃,ln,qp,qs,qcp,qcn,max,up,down⟩ := hit_pair unrep pos sq
    (fun p pp pd => ((le_max_left ..).trans KY).trans_lt (big p pp pd)) rr
  have pd : p∣D := (dvd_mul_right p q).trans dv
  have qd : q∣D := (dvd_mul_left q p).trans dv
  have yl := big p pp pd
  have lead : (a:ZMod p)≠0 := fun e => (not_le.mpr (((le_max_right ..).trans KY).trans_lt yl))
    (Nat.le_of_dvd (Int.natAbs_pos.mpr ha) (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp e)))
  let : Fact p.Prime := ⟨pp⟩
  obtain ⟨r,hr,_⟩ := CubicHarmonicRootLabels.of_factor lead cp (Int.natCast_dvd.mpr pd)
  have root := (CubicHarmonicRootLabels.spec pp hr).root
  have pq : p*q<p*p^24001 := by
    calc _≤D := Nat.le_of_dvd pos dv
         _<Y^24002 := height
         _≤p^24002 := Nat.pow_le_pow_left yl.le _
         _=p*p^24001 := by rw [pow_succ p 24001,Nat.mul_comm]
  have card : q.primeFactors.card≤24001 := by
    by_contra! many
    have pow : Y^24002≤Y^q.primeFactors.card := Nat.pow_le_pow_right yp (by omega)
    have each : Y^q.primeFactors.card≤∏l∈q.primeFactors,l := by
      rw [←prod_const];apply prod_le_prod'
      intro l hl
      obtain ⟨lp,ld,_⟩ := Nat.mem_primeFactors.mp hl
      exact (big l lp (ld.trans qd)).le
    rw [Nat.prod_primeFactors_of_squarefree qs] at each
    exact (not_lt_of_ge ((pow.trans each).trans (Nat.le_of_dvd pos qd))) height
  refine ⟨p,pp,⟨Or.inr ⟨(r:ZMod p),root⟩,pp,l₃,ln,q,qp,qs,?_,card,qcp,qcn,max,up,down⟩,
    Int.natCast_dvd.mpr pd⟩
  exact Nat.lt_of_mul_lt_mul_left pq

#print axioms obstruction
end ThreeCubesResearch.BoundedDensityCubeCancellation
