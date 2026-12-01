import EnergyWheel
import ShiftedPrimeTheorem

/-! Fixed-class prime distribution for the preliminary Westzynthius sieve. -/
namespace A399669.Westzynthius
open Finset Filter Real Topology

def eligible (m : ℕ) (P : Finset ℕ) (X : ℕ) :=
  X.primesLE.filter fun q => ∀p∈P, ¬m*q ≡ 1 [MOD p]

private theorem sieve_set (A : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∃ P : Finset ℕ, (∀p∈P,p.Prime ∧ A<p) ∧ (∏p∈P,(1-(p.totient:ℝ)⁻¹))<ε := by
  obtain ⟨P,hP,_,_,h⟩ := Energy.exists_small_cell_density A hε
  refine ⟨P,hP,?_⟩
  rw [(Energy.wheel_product P (fun p hp => (hP p hp).1)).2] at h
  apply lt_of_le_of_lt _ h
  apply Finset.prod_le_prod
  · intro p hp
    exact sub_nonneg.2 (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.totient_pos.2 (hP p hp).1.pos))
  · intro p hp
    have hp' := (hP p hp).1
    have h2 : (2:ℝ)≤p := by exact_mod_cast hp'.two_le
    rw [Energy.cellDensity_prime hp',Nat.totient_prime hp',Nat.cast_sub hp'.one_le,Nat.cast_one]
    apply sub_le_sub_left
    rw [←one_div,div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (by linarith)]
    nlinarith

private theorem wheel_majorant {A m : ℕ} (hm : m∈Icc 1 A) {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ A<p) :
    ∃ a : ℕ, (∀p∈P,p.Prime ∧ a.Coprime p) ∧
      ∀ X, eligible m P X ⊆ shiftedWheel a 1 P X := by
  let D := ∏p∈P,p
  have hD : 0<D := prod_pos fun p hp => (hP p hp).1.pos
  let : NeZero D := ⟨hD.ne'⟩
  have hc : m.Coprime D := Nat.coprime_prod_right_iff.2 fun p hp =>
    ((hP p hp).1.coprime_iff_not_dvd.2 fun hd =>
      ((mem_Icc.1 hm).2.trans_lt (hP p hp).2).not_ge (Nat.le_of_dvd (mem_Icc.1 hm).1 hd)).symm
  let a := ((m:ZMod D)⁻¹).val
  have hi : m*a ≡ 1 [MOD D] := (ZMod.natCast_eq_natCast_iff ..).1 (by
    rw [Nat.cast_mul,Nat.cast_one,show (a:ZMod D)=(m:ZMod D)⁻¹ from ZMod.natCast_zmod_val _,ZMod.coe_mul_inv_eq_one _ hc])
  have hip p (hp : p∈P) : m*a ≡ 1 [MOD p] := hi.of_dvd (dvd_prod_of_mem _ hp)
  refine ⟨a,fun p hp => ⟨(hP p hp).1,Nat.coprime_of_mul_modEq_one m (by simpa [Nat.mul_comm a m] using hip p hp)⟩,?_⟩
  intro X q hq
  obtain ⟨hpr,hw⟩ := mem_filter.1 hq
  exact mem_filter.2 ⟨hpr,Nat.modEq_one,fun p hp e => hw p hp ((e.mul_left m).trans (hip p hp))⟩

/-- A single sieve set gives the stated prime-count bound, simultaneously
for all the finitely many possible small cofactors. -/
theorem sparse_eligible (A : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∃ P : Finset ℕ, (∀p∈P,p.Prime ∧ A<p) ∧ ∀ᶠ X : ℕ in atTop, ∀ m∈Icc 1 A,
      ((eligible m P X).card:ℝ)*log X/X<ε := by
  obtain ⟨P,hP,hsmall⟩ := sieve_set A hε
  refine ⟨P,hP,(eventually_all_finset _).2 ?_⟩
  intro m hm
  obtain ⟨a,ha,hsub⟩ := wheel_majorant hm hP
  have hlim := shiftedWheel_density primeClassAsymptotic a P ha 1 (by decide) (Nat.coprime_one_right _)
    (fun _ _ => Nat.coprime_one_left _)
  simp only [Nat.totient_one,Nat.cast_one,inv_one,one_mul] at hlim
  filter_upwards [hlim.eventually_lt_const hsmall,eventually_ge_atTop (1:ℕ)] with X hx hX
  have hlog : 0≤log (X:ℝ) := log_nonneg (by exact_mod_cast hX)
  exact lt_of_le_of_lt (by gcongr;exact hsub X) hx

/-- For fixed smoothness threshold and fixed interval multiplier, smooth
integers are negligible on the prime number theorem scale. -/
theorem smooth_negligible (A Z : ℕ) :
    Tendsto (fun Y : ℕ => (((A*Y).smoothNumbersUpTo (Z+1)).card:ℝ)*log Y/Y) atTop (𝓝 0) := by
  let C : ℝ := 2^(Z+1).primesBelow.card*sqrt A
  have hlim := (isLittleO_log_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).tendsto_div_nhds_zero
  have hl := (hlim.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul C
  rw [mul_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with Y hY
    have hlog : 0≤log (Y:ℝ) := log_nonneg (by exact_mod_cast hY)
    positivity
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with Y hY
    have hlog : 0≤log (Y:ℝ) := log_nonneg (by exact_mod_cast hY)
    have hy : (0:ℝ)<Y := by exact_mod_cast hY
    have hs : ((A*Y).sqrt:ℝ) ≤ sqrt ((A:ℝ)*Y) := (le_sqrt (by positivity) (by positivity)).2
      (by exact_mod_cast Nat.sqrt_le' (A*Y))
    have hcard : (((A*Y).smoothNumbersUpTo (Z+1)).card:ℝ) ≤ (2:ℝ)^(Z+1).primesBelow.card*(A*Y).sqrt :=
      by exact_mod_cast Nat.smoothNumbersUpTo_card_le (A*Y) (Z+1)
    have hc := hcard.trans (mul_le_mul_of_nonneg_left hs (by positivity))
    rw [Real.sqrt_mul (by positivity : 0≤(A:ℝ)),←mul_assoc] at hc
    change _ ≤ C*(log (Y:ℝ)/(Y:ℝ)^(1/2:ℝ))
    rw [←sqrt_eq_rpow]
    calc
      _ ≤ (C*sqrt Y)*log Y/Y := by gcongr
      _ = _ := by
        have hs0 := Real.sqrt_pos.2 hy
        field_simp
        rw [Real.sq_sqrt hy.le]
        ring

end A399669.Westzynthius
#print axioms A399669.Westzynthius.sparse_eligible
#print axioms A399669.Westzynthius.smooth_negligible
