import Dec30RNEstimate
import Dec30RNLocal

/-! Product density for the allowed slope sets of the coherent sampler. -/
namespace ThreeCubesResearch.RN

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

open QC.Draw Stride FX.Mesh
variable {m a b c : ℤ} {A : Anchor m} {K : Pack A} {p q d L g : ℕ}


def coeff (K : Pack A) : ∀ i : K.P, Trip (ZMod i.val) → ℝ :=
  fun i => err (K.Choices i)

def charge (K : Pack A) (d : ℕ) (v : Trip ℤ) := density (K.rest d) (coeff K) v

theorem coeff_law (i : K.P) : Law i.val (coeff K i) := fit _ (K.many i)

theorem charge_pos (K : Pack A) (d : ℕ) (v : Trip ℤ) : 0 ≤ charge K d v :=
  positive coeff_law _ _

theorem prod_dvd (K : Pack A) (d : ℕ) : K.Gd d ∣ d := by
  rw [← Int.natCast_dvd_natCast,Pack.Gd,Nat.cast_prod]
  apply Finset.prod_dvd_of_coprime
  · intro i _ j _ e
    change IsCoprime (i.val:ℤ) (j.val:ℤ)
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
    exact K.pair i.property j.property (fun f => e (Subtype.ext f))
  exact fun i hi => Int.natCast_dvd_natCast.mpr (mem_filter.mp hi).2

theorem eval_charge (K : Pack A) (hd : 0 < d) (x : ℤ)
    (y : 1 < L) (s : (48^d.primeFactors.card)^4 ≤ L) (t : d ≤ L^12) :
    ∑ v ∈ region x L, charge K d v ≤ (25:ℝ)^24 * (9*(L:ℝ)^3) := by
  apply estimate _ coeff_law x y
  · exact (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (K.restrict hd)) _).trans s
  · exact (Nat.le_of_dvd hd (prod_dvd K d)).trans t
  intro i j n
  exact K.pair i.property j.property (fun f => n (Subtype.ext f))

#print axioms eval_charge
#print axioms charge_pos

end
end ThreeCubesResearch.RN
