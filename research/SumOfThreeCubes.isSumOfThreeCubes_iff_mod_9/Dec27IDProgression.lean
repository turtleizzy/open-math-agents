import Dec27IDDifferences
import Mathlib.FieldTheory.Finite.Basic

/-! Every nonempty closed invariant set for two coprime multipliers
contains a rational number. A set without rationals would contain
complete arithmetic progressions of arbitrarily fine spacing. -/

namespace ThreeCubesResearch.ID
open Set

variable {p q m : ℕ} {E : Set ℝ}

theorem CircleSet.pow (h : CircleSet p q E) (k : ℕ) : CircleSet (p^k) (q^k) E :=
  ⟨h.closed,h.period,by rw [Nat.cast_pow];exact h.fst.pow _,
    by rw [Nat.cast_pow];exact h.snd.pow _⟩

private theorem shift_fixed {r : ℕ} (hr : r ≡ 1 [MOD m]) (hm : 0<m) :
    ∃ z : ℤ, (r:ℝ)*(1/m) = 1/m + z := by
  obtain ⟨z,hz⟩ := hr.symm.dvd
  have hz' : (r:ℝ)-1=(m:ℝ)*z := by exact_mod_cast hz
  refine ⟨z,?_⟩
  have hm' : (m:ℝ)≠0 := by positivity
  field_simp
  linarith only [hz']

private theorem shift_invariant {F : Set ℝ} {r : ℕ} (hm : 0<m)
    (h : CircleSet p q F) (hs : Stable r F) (hr : r ≡ 1 [MOD m]) :
    Stable r (F ∩ (fun x : ℝ => x-(1:ℝ)/m) ⁻¹' F) := by
  rintro x ⟨hx,hx'⟩
  obtain ⟨z,hz⟩ := shift_fixed hr hm
  refine ⟨hs _ hx,?_⟩
  change (r:ℝ)*x-1/m ∈ F
  have hh := h.period _ (hs (x-1/m) hx') z
  rw [mul_sub,hz] at hh
  rwa [show (r:ℝ)*x-1/m = (r:ℝ)*x-(1/m+z)+z by ring]

private theorem progression (h : CircleSet p q E) (hb : Bases p q) (hne : E.Nonempty)
    (ht : ∀ x ∈ E, ¬Torsion x) (hm : 0<m)
    (hp : p ≡ 1 [MOD m]) (hq : q ≡ 1 [MOD m]) (k : ℕ) :
    ∃ F : Set ℝ, CircleSet p q F ∧ F.Nonempty ∧
      ∀ x ∈ F, ∀ j : ℕ, j ≤ k → x-j*(1:ℝ)/m ∈ E := by
  let a := (1:ℝ)/m
  have ha : 0<a := by unfold a;positivity
  induction k with
  | zero =>
    refine ⟨E,h,hne,?_⟩
    intro x hx j hj
    simpa [show j=0 by omega] using hx
  | succ k ih =>
    obtain ⟨F,hF,⟨u,hu⟩,hsub⟩ := ih
    have hu' : u∈E := by simpa using hsub u hu 0 (by omega)
    obtain ⟨z,hz,hz'⟩ := hF.shift hb hu (ht _ hu') ha
    let f := fun x : ℝ => x-a
    refine ⟨F ∩ f ⁻¹' F,⟨hF.closed.inter (hF.closed.preimage (by unfold f;fun_prop)),
      ?_,shift_invariant hm hF hF.fst hp,shift_invariant hm hF hF.snd hq⟩,
      ⟨z+a,hz',by change z+a-a ∈ F;rwa [add_sub_cancel_right]⟩,?_⟩
    · rintro x ⟨hx,hx'⟩ c
      refine ⟨hF.period x hx c,?_⟩
      change x+c-a ∈ F
      rw [add_sub_right_comm]
      exact hF.period _ hx' _
    rintro x ⟨hx,hx'⟩ j hj
    cases j with
    | zero => exact hsub _ hx _ (by omega)
    | succ j =>
      have hh := hsub (x-a) hx' j (by omega)
      rw [show x-↑(j+1)*(1:ℝ)/m=x-a-j*1/m by unfold a;push_cast;ring]
      exact hh

theorem CircleSet.torsion (h : CircleSet p q E) (hb : Bases p q) (hne : E.Nonempty) :
    ∃ x ∈ E, Torsion x := by
  by_contra! ht
  apply ht 0 _ ⟨1,by decide,0,by simp⟩
  rw [←h.closed.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
  let m := p*q*N+1
  have hm : 0<m := Nat.succ_pos _
  have hp' := hb.pgt
  have hq' := hb.qgt
  have hN' : N≤m := (Nat.le_mul_of_pos_left N
    (mul_pos (by omega : 0<p) (by omega : 0<q))).trans (Nat.le_succ _)
  have hm' : 0<(m:ℝ) := by positivity
  have hsmall : (1:ℝ)/m < ε := (one_div_lt hm' he).mpr
    (hN.trans_le (by exact_mod_cast hN'))
  have hco : (p*q*N).Coprime m := Nat.coprime_self_add_right.mpr (by simp)
  have hpc := Nat.Coprime.of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right p q) N) hco
  have hqc := Nat.Coprime.of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left q p) N) hco
  obtain ⟨F,hF,⟨x,hx⟩,hf⟩ := progression (h.pow m.totient)
    (hb.pow (Nat.totient_pos.mpr hm)) hne ht hm
    (Nat.ModEq.pow_totient hpc) (Nat.ModEq.pow_totient hqc) m
  let y := Int.fract x
  have hy : 0≤y := Int.fract_nonneg _
  have hy' : y<1 := Int.fract_lt_one _
  let j := ⌊y*m⌋₊
  have hj : j < m := (Nat.floor_lt (mul_nonneg hy hm'.le)).mpr
    (by simpa using mul_lt_mul_of_pos_right hy' hm')
  refine ⟨y-j*(1:ℝ)/m,hf y (hF.fract hx) _ hj.le,?_⟩
  have h1 : (j:ℝ)/m ≤ y := (div_le_iff₀ hm').mpr
    (Nat.floor_le (mul_nonneg hy hm'.le))
  have h2 : y < ((j:ℝ)+1)/m := (lt_div_iff₀ hm').mpr (Nat.lt_floor_add_one _)
  rw [add_div] at h2
  rw [Real.dist_eq,zero_sub,abs_neg,mul_one,abs_of_nonneg (sub_nonneg.mpr h1)]
  linarith only [h2,hsmall]

#print axioms CircleSet.torsion
end ThreeCubesResearch.ID
