import DensitySquareBounds
import DensitySquareLimit
import DensityRationalStatement

namespace SomuTran.Density
open Filter Topology

/-- The finite approximation uses only natural congruences, certified practical
seeds and enumeration of finitely many candidates for each local square root. -/
def squareGoodTest (p n : ℕ) : Bool :=
  decide (p.Prime ∧ 5 ≤ p ∧ ∃ r∈Finset.range p, 0 < r ∧ r^2 ≡ 16*n [MOD p])

lemma squareGoodTest_iff (p n : ℕ) : squareGoodTest p n=true ↔ Good 4 n p := by
  rw [squareGoodTest,decide_eq_true_eq]
  constructor
  · rintro ⟨hp,h5,r,hr,hr0,he⟩
    let : NeZero p := ⟨hp.ne_zero⟩
    have hlt := Finset.mem_range.1 hr
    have hr' : (r:ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff ..).not.2 (fun hd => hlt.not_ge (Nat.le_of_dvd hr0 hd))
    refine ⟨hp,h5,squarePrimeEligible h5,r,hr',?_⟩
    have hh := (ZMod.natCast_eq_natCast_iff ..).2 he
    push_cast at hh
    norm_num
    exact hh
  · rintro ⟨hp,h5,_,w,hw,he⟩
    let : NeZero p := ⟨hp.ne_zero⟩
    refine ⟨hp,h5,w.val,Finset.mem_range.2 w.val_lt,?_,?_⟩
    · exact Nat.pos_of_ne_zero (fun h => hw (by simpa [h] using (ZMod.natCast_zmod_val w).symm))
    · apply (ZMod.natCast_eq_natCast_iff ..).1
      push_cast
      norm_num at he
      simpa using he

/-- Compute the numerator and denominator for any prescribed finite set of primes. -/
def squareFraction (P : Finset ℕ) : ℕ × ℕ :=
  (((Finset.range (squareSeedPeriod P)).filter (fun n => ∃ p∈P,
      squareGoodTest p n=true ∧ n%seedPeriod p∈seedRows 4 p)).card,squareSeedPeriod P)

lemma squareFraction_eq (P : Finset ℕ) :
    squareSeedFraction P=(squareFraction P).1/((squareFraction P).2:ℝ) := by
  classical
  simp only [squareSeedFraction,squareSeedRows,squareFraction,squareSeeded]
  congr 3
  apply Finset.filter_congr
  intro n _
  simp only [squareGoodTest_iff,squareSeeded]

/-- Every finite set of k distinct primes at least five computes the density
of practical-plus-square numbers with absolute error at most (2/3)^k. -/
theorem square_density_interval (P : Finset ℕ) (hP : ∀ p∈P,p.Prime ∧ 5 ≤ p) :
    let q : ℝ := (squareFraction P).1/((squareFraction P).2:ℝ)
    q ≤ squareDensity ∧ squareDensity ≤ q+(2/3:ℝ)^P.card := by
  dsimp only
  rw [←squareFraction_eq]
  refine ⟨squareSeedFraction_le P,?_⟩
  obtain ⟨d,hd,ht⟩ := noSquareSplit_density P hP
  have he : (fun n => ∀ p∈P,¬Good 4 n p) = fun n => ¬∃ p∈P,Good 4 n p := by
    funext n
    simp
  rw [he] at ht
  by_contra! hh
  let ε := (squareDensity-(squareSeedFraction P+(2/3:ℝ)^P.card))/4
  have hε : 0<ε := by dsimp [ε];linarith
  have hl := (square_multiplicity_density (by decide : 1≤1)).eventually
    (lt_mem_nhds (show squareDensity-ε<squareDensity by linarith))
  have hu := ht.eventually (gt_mem_nhds (show d<d+ε by linarith))
  obtain ⟨X,hl',hu',ha⟩ := (hl.and (hu.and (square_upper_approx P (by decide : 1≤1) hε))).exists
  change squareDensity-ε < _ at hl'
  change _ < d+ε at hu'
  dsimp [ε] at *
  linarith

/-- A single limiting density for every fixed positive multiplicity at every
order covered by the Somu–Tran conjectures; the count expands to all natural indices. -/
theorem SourceStatement.all_orders_density {s K : ℕ} (hs : 4 ≤ s) (hK : 1 ≤ K) :
    Tendsto (fun X : ℕ => (propCount (fun n => K ≤ SourceStatement.representationCount s n) X:ℝ)/X)
      atTop (𝓝 (if s=4 then squareDensity else (densityFraction s).1/((densityFraction s).2:ℝ))) := by
  have he := funext (fun n => propext (SourceStatement.many_iff_count hs K n))
  rw [←he]
  split_ifs with h
  · subst s
    exact square_multiplicity_density hK
  · exact multiplicity_density_rational (by omega) hK

end SomuTran.Density
#print axioms SomuTran.Density.square_density_interval
#print axioms SomuTran.Density.SourceStatement.all_orders_density
