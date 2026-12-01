import WestzynthiusSurvivors

namespace A399669.Westzynthius
open Finset Filter Real Topology

def reserve (Y : ℕ) := (2*Y).primesLE \ Y.primesLE

/-- The reserve interval (Y,2Y] contains asymptotically Y/log Y primes. -/
theorem reserve_density :
    Tendsto (fun Y : ℕ => ((reserve Y).card:ℝ)*log Y/Y) atTop (𝓝 1) := by
  let f (N : ℕ) := ((N.primesLE.card:ℝ)*log N/N)
  have h : Tendsto f atTop (𝓝 1) := by
    simpa only [f,Nat.modEq_one,Finset.filter_true,Nat.totient_one,Nat.cast_one,inv_one] using
      primeClassAsymptotic 1 0 (by decide) (by decide)
  have h2 : Tendsto (fun Y : ℕ => 2*Y) atTop atTop := tendsto_atTop_mono (fun Y => by change Y≤2*Y;omega) tendsto_id
  have hl := ((tendsto_const_nhds (x:=log 2)).div_atTop
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))).comp h2
  have hbig := h.comp h2
  have hh := ((hbig.sub (hbig.mul hl)).const_mul 2).sub h
  norm_num at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with Y hY
  have hsub : Y.primesLE⊆(2*Y).primesLE := Nat.primesLE_mono (by omega)
  have hy : 0<(Y:ℝ) := by exact_mod_cast (show 0<Y by omega)
  have hbiglog : log (2*(Y:ℝ))≠0 := (log_pos (by linarith [show 1<(Y:ℝ) by exact_mod_cast hY])).ne'
  change 2*(f (2*Y)-f (2*Y)*(log 2/log (2*(Y:ℝ))))-f Y=_
  rw [reserve,card_sdiff_of_subset hsub,Nat.cast_sub (card_le_card hsub)]
  dsimp only [f]
  push_cast
  field_simp
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hy.ne']
  ring

theorem reserve_abundant :
    ∀ᶠ Y : ℕ in atTop, (1/2:ℝ) < ((reserve Y).card:ℝ)*log Y/Y :=
  reserve_density.eventually (lt_mem_nhds (by norm_num : (1/2:ℝ)<1))

/-- The remaining integers can be assigned distinct reserve primes for all
sufficiently large choices of the scale. -/
theorem cover_budget (A : ℕ) (hA : 0<A) :
    ∃ (P : Finset ℕ) (Z : ℕ), (∀p∈P,p.Prime ∧ A<p ∧ p≤Z) ∧ A≤Z ∧
      ∀ᶠ Y : ℕ in atTop, (survivors A Z Y P).card≤(reserve Y).card := by
  obtain ⟨P,Z,hP,hZ,h⟩ := exists_sparse_survivors A hA
  refine ⟨P,Z,hP,hZ,?_⟩
  filter_upwards [h,reserve_abundant,eventually_ge_atTop (2:ℕ)] with Y hs hr hY
  have hy : 1<(Y:ℝ) := by exact_mod_cast hY
  have hw : 0<log (Y:ℝ)/Y := div_pos (log_pos hy) (by linarith)
  rw [mul_div_assoc] at hs hr
  have hh : ((survivors A Z Y P).card:ℝ)*(log Y/Y) < (reserve Y).card*(log Y/Y) :=
    hs.trans ((by norm_num : (1/10:ℝ)<1/2).trans hr)
  exact_mod_cast (lt_of_mul_lt_mul_right hh hw.le).le

end A399669.Westzynthius
#print axioms A399669.Westzynthius.reserve_density
#print axioms A399669.Westzynthius.reserve_abundant
#print axioms A399669.Westzynthius.cover_budget
