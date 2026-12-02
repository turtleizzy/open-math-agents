import GreedyCubeTwists
import BoundedDensityCubeCancellation
import HarmonicFailurePatterns

/-! Positive harmonic density of a single set of primes with compatible
witnesses. Every finite subset consists of prime-denominator points on
one common, unrepresented cube twist. -/
noncomputable section
namespace ThreeCubesResearch.CommonCubeTwistPatterns
open Finset Filter SumOfThreeCubes GreedyCubeTwists HarmonicFailurePatterns
  PrimeDenominatorForms DegreeOnePrimeEuler SquarefreeMertensBlocks SquarefreeBonferroni
  CubicHarmonicRoughRows CubicHarmonicAvoidance
open scoped Classical Topology

theorem density (n : ℤ) (adm : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]))
    (no : ¬IsSumOfThreeCubes n) :
    ∃a b c d : ℤ,a≠0 ∧ IsCoprime a d ∧ Irreducible (polynomial a b c d) ∧
    ∀ K : ℕ,∃δ : ℝ,0<δ ∧ ∀ᶠ X : ℕ in atTop,δ*Real.log (Real.log X)≤
      exceptionalMass (fun p => HasRoot a b c d p ∧ Rejected n K p) X := by
  obtain ⟨a,b,c,d,ha,cop,irr,repr⟩ := of_admissible adm no
  refine ⟨a,b,c,d,ha,cop,irr,?_⟩
  intro K
  let T := max K a.natAbs
  apply CubicHarmonicBlockingDensity.density classical_mertens a b c d ha cop irr _ T
  intro z cp nz sq rough
  let f := val a b c d z
  have rep : Rep n f.natAbs := by
    have h := repr z.1 z.2
    change IsSumOfThreeCubes (f^3*n) at h
    change IsSumOfThreeCubes ((f.natAbs:ℤ)^3*n)
    rw [Int.natCast_natAbs]
    rcases abs_choice f with e|e
    · rw [e];exact h
    · rw [e];obtain ⟨x,y,z,eq⟩ := h
      exact ⟨-x,-y,-z,by linear_combination -eq⟩
  have large (p : ℕ) (pr : p.Prime) (dv : p∣f.natAbs) : T<p := by
    by_contra! le
    exact rough p ((mem_pool p T).mpr ⟨pr,le⟩) (Int.natCast_dvd.mpr dv)
  obtain ⟨p,dv,rej⟩ := hits no (Int.natAbs_pos.mpr nz) sq
    (fun p pr pd => (le_max_left ..).trans_lt (large p pr pd)) rep
  have pr := rej.2.1
  have lead : (a:ZMod p)≠0 := fun e => (not_le.mpr ((le_max_right ..).trans_lt (large _ pr dv)))
    (Nat.le_of_dvd (Int.natAbs_pos.mpr ha) (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp e)))
  let : Fact p.Prime := ⟨pr⟩
  obtain ⟨r,hr,_⟩ := CubicHarmonicRootLabels.of_factor lead cp (Int.natCast_dvd.mpr dv)
  exact ⟨p,pr,⟨Or.inr ⟨(r:ZMod p),(CubicHarmonicRootLabels.spec pr hr).root⟩,rej⟩,Int.natCast_dvd.mpr dv⟩

theorem patterns (n : ℤ) (adm : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]))
    (no : ¬IsSumOfThreeCubes n) :
    ∃a b c d : ℤ,a≠0 ∧ IsCoprime a d ∧ Irreducible (polynomial a b c d) ∧
    ∀ K : ℕ,∃B : ℕ,0<B ∧ ∀ M h : ℕ,0<M → 0<h → ∀color : ℕ → Fin M,∀L : ℕ,
    ∃j q : ℕ,L≤j ∧ 0<q ∧ Squarefree q ∧ q∣primorial (2^(j+1)) ∧ q≤4^(2^(j+1)) ∧ ¬Rep n q ∧
      (∀l : ℕ,l.Prime → l∣q → K<l ∧ l≤2^(j+1)) ∧
      Nonempty (Pairs (fun p => HasRoot a b c d p ∧ q.Coprime p ∧ Rep n (p*q))
        M color j (128*h*(B*M)^2*(j+1)^2) h) := by
  obtain ⟨a,b,c,d,ha,cop,irr,all⟩ := density n adm no
  refine ⟨a,b,c,d,ha,cop,irr,?_⟩
  intro K
  obtain ⟨δ,dp,mass⟩ := all K
  obtain ⟨B,bp,win⟩ := symmetric_windows dp mass
  refine ⟨B,bp,?_⟩
  intro M h mp hp color L
  obtain ⟨j,jl,⟨pat⟩⟩ := win M h mp hp color L
  let X := 2^(j+1)
  let q := den n K (X+1)
  obtain ⟨qp,sq,dv,ub,non,range,common⟩ := GreedyCubeTwists.common no K X
  refine ⟨j,q,jl,qp,sq,dv,ub,non,range,⟨⟨pat.start,pat.sum,pat.tag,pat.pairs,pat.count,?_,pat.separate⟩⟩⟩
  intro t ht
  obtain ⟨tc,sm,data⟩ := pat.data t ht
  refine ⟨tc,sm,?_⟩
  intro p pt
  obtain ⟨lo,hi,pr,⟨root,rej⟩,rest⟩ := data p pt
  exact ⟨lo,hi,pr,⟨root,common p hi rej⟩,rest⟩

#print axioms density
#print axioms patterns
end ThreeCubesResearch.CommonCubeTwistPatterns
