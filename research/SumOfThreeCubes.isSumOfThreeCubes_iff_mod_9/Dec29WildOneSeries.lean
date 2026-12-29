import Dec29WildOneFinal
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.RingTheory.PowerSeries.Inverse

/-! Realizing the residue ring and first digit on series over the integers adjoined a square root of three. -/
namespace ThreeCubesResearch.WildOne

open PowerSeries
local notation "F" => ZMod 3
local notation "Z3" => Zsqrtd ((3:ℕ):ℤ)
local notation "rt" => (Zsqrtd.sqrtd : Z3)
local notation "O" => PowerSeries Z3
local notation "K" => PowerSeries (ZMod 3)

theorem nonsquare_three : Zsqrtd.Nonsquare 3 := by
  constructor
  intro n
  by_cases h : n ≥ 2
  · nlinarith
  · interval_cases n <;> decide

def digit0 : Z3 →+* F where
  toFun z := z.re
  map_zero' := by simp
  map_one' := by simp
  map_add' z w := by simp
  map_mul' z w := by simp [show (3 : F) = 0 by decide]

def digit1 : Z3 →+ F where
  toFun z := z.im
  map_zero' := by simp
  map_add' z w := by simp

theorem digit1_mul (u v : Z3) :
    digit1 (u*v) = digit0 u * digit1 v + digit1 u * digit0 v := by
  change (((u*v).im : ℤ) : F) = (u.re : F) * v.im + u.im * v.re
  simp

theorem constant_kernel (u : Z3) : digit0 u = 0 ↔ rt ∣ u := by
  constructor
  · intro h
    change (u.re : F) = 0 at h
    obtain ⟨j, hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h
    refine ⟨⟨u.im, j⟩, ?_⟩
    rw [Zsqrtd.muld_val]
    exact Zsqrtd.ext hj rfl
  · rintro ⟨y, rfl⟩
    rw [map_mul, show digit0 rt = 0 by decide, zero_mul]

theorem surj0 : Function.Surjective digit0 := by
  intro a
  refine ⟨⟨a.val, 0⟩, ?_⟩
  change ((↑a.val : ℤ) : F) = a
  simp

noncomputable def jet1 : O →+ K where
  toFun z := PowerSeries.mk (fun i => digit1 (coeff i z))
  map_zero' := by apply PowerSeries.ext; intro i; simp
  map_add' z w := by apply PowerSeries.ext; intro i; simp

@[simp] theorem coeff_jet1 (i : ℕ) (u : O) : coeff i (jet1 u) = digit1 (coeff i u) :=
  coeff_mk i (fun j => digit1 (coeff j u))

theorem jet_mul (u v : O) : jet1 (u*v) =
    PowerSeries.map digit0 u * jet1 v + jet1 u * PowerSeries.map digit0 v := by
  apply PowerSeries.ext
  intro i
  simp only [coeff_jet1, coeff_mul, map_add, map_sum, coeff_map, digit1_mul, Finset.sum_add_distrib]

theorem rt_sq : (C rt : O)^2 = 3 := by
  rw [pow_two, ← map_mul, Zsqrtd.dmuld]
  norm_num
  exact map_ofNat _ _

theorem jet_rt : jet1 (C rt) = 1 := by
  apply PowerSeries.ext
  intro i
  rw [coeff_jet1, coeff_C, coeff_one]
  split
  · decide
  · exact map_zero _

#print axioms jet_mul
#print axioms rt_sq

end ThreeCubesResearch.WildOne
