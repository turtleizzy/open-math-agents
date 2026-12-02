import ResidualNormSieve

/-! The Eisenstein class tests leave only the coefficient 646 up to 1000,
uniformly in the original three coordinates. -/

namespace ThreeCubesResearch.ResidualNormSmall
open QuadraticAlgebra EisensteinResidual ResidualNormSieve

private def shortlist : List ℕ := [457,475,502,506,551,569,673,677,722,799,835,862,911,943]

private theorem shortlist_complete : (List.range 1001).all (fun m =>
    decide (m<457 ∨ m=646) || shortlist.contains m || !JoinedResidualSieve.possible m)=true := by
  decide +kernel

private def leaf (m : ℕ) (j k : ℤ) : Bool :=
  let N := j*j-j*k+k*k
  if 0<N ∧ N∣(m:ℤ) ∧ j.gcd k=1 ∧ j%3=1 ∧ k%3=1 then !pass m j k else true

private def grid (m : ℕ) := (List.range 25).all fun i =>
  (List.range 25).all fun l => leaf m (3*(i:ℤ)-35) (3*(l:ℤ)-35)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 18000000 in
private theorem checked : shortlist.all grid=true := by decide +kernel

theorem cofactor {m : ℕ} {x y z u : ℤ} (free : CubeFreeResidual.CubeFree m)
    (rep : x^3+y^3+z^3=114) (residual : z^3+(m:ℤ)*u^3=114) : m=646 ∨ 1000<m := by
  by_contra! fail
  have H := List.all_eq_true.mp shortlist_complete m (List.mem_range.mpr (by omega))
  have lower := PureCubic425Bound.cofactor_ge_457 free rep residual
  have mem : m∈shortlist := by simpa [show ¬m<457 by omega,fail.1,JoinedResidualSieve.necessary rep residual] using H
  have row := List.all_eq_true.mp checked _ mem
  obtain ⟨d,nd,pd,cop,hj,hk,passes⟩ := necessary free rep residual
  have positive : 0<(m:ℤ) := by exact_mod_cast (by omega : 0<m)
  have cap : d.norm≤1000 := (Int.le_of_dvd positive pd).trans (by exact_mod_cast fail.2)
  have norm : d.norm=d.re*d.re-d.re*d.im+d.im*d.im := by rw [norm_formula];ring
  rw [norm] at nd pd cap
  have bound (j k : ℤ) (h : j*j-j*k+k*k≤1000) : -37≤j ∧ j≤37 := by
    have q : 3*j^2≤4000 := by nlinarith [sq_nonneg (2*k-j)]
    constructor
    · by_contra! low
      have H := mul_self_le_mul_self (by decide : (0:ℤ)≤38) (show 38≤ -j by omega)
      nlinarith
    · by_contra! high
      have H := mul_self_le_mul_self (by decide : (0:ℤ)≤38) (show 38≤j by omega)
      nlinarith
  obtain ⟨jlo,jhi⟩ := bound _ _ cap
  obtain ⟨klo,khi⟩ := bound d.im d.re (by linear_combination cap)
  let i := ((d.re+35)/3).toNat
  let l := ((d.im+35)/3).toNat
  have re : 3*(i:ℤ)-35=d.re := by dsimp [i];omega
  have im : 3*(l:ℤ)-35=d.im := by dsimp [l];omega
  have r1 := List.all_eq_true.mp row i (List.mem_range.mpr (by omega))
  have r2 := List.all_eq_true.mp r1 l (List.mem_range.mpr (by omega))
  simp [re,im,leaf,nd,pd,Int.isCoprime_iff_gcd_eq_one.mp cop,hj,hk,passes] at r2

end ThreeCubesResearch.ResidualNormSmall
