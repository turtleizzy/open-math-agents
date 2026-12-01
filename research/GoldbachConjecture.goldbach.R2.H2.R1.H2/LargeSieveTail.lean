import MangoldtMoments

/-! Partial summation at the exact Goldbach cutoff for a primitive character
mean value estimate. The raw mean uses unrestricted von Mangoldt sums and
the usual r/φ(r) weight. -/
namespace GoldbachConductor
open Finset DirichletCharacter
noncomputable section

open Classical in
def rawPrimitiveMoment (n r : ℕ) : ℝ :=
  ∑ χ : DirichletCharacter ℂ r with χ.IsPrimitive, ‖psiTwist n χ‖

def rawMean (n t : ℕ) : ℝ :=
  ∑ r ∈ Icc 1 t, ((r:ℝ)/r.totient) * rawPrimitiveMoment n r

theorem nonprincipal_primitive_mean {r : ℕ} (hr : 1 < r) (n : ℕ) :
    primitivePsiMoment n r = rawPrimitiveMoment n r := by
  classical
  let : NeZero r := ⟨by omega⟩
  apply sum_congr rfl
  intro χ hχ
  have hp := (mem_filter.mp hχ).2
  have hne : χ ≠ 1 := by
    intro h
    subst χ
    have h1 := (@conductor_one ℂ _ r _)
    rw [IsPrimitive, h1] at hp
    omega
  simp [psiMoment, hne]

theorem partial_reciprocal_sum (F : ℕ → ℝ) {R D : ℕ} (hR : 0 < R) (hD : R ≤ D) :
    (∑ r ∈ Ioc R D, F r / r) =
      (∑ r ∈ Ioc R D, F r) / D +
      ∑ t ∈ Ico R D, (∑ r ∈ Ioc R t, F r) / ((t:ℝ)*(t+1)) := by
  induction D, hD using Nat.le_induction with
  | base => simp
  | succ D hRD ih =>
    rw [sum_Ioc_succ_top hRD, ih, sum_Ioc_succ_top hRD, sum_Ico_succ_top hRD]
    have hD0 : (D:ℝ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
    push_cast
    field_simp [hD0]
    ring

/-- If a raw primitive mean is bounded by A(t) for R≤t≤D, this produces an
explicit bound for the whole large-conductor portion, retaining the harmonic
decay of the exact conductor weights. -/
theorem primitive_large_conductor_bound {n R : ℕ} (hn : 1000000 < n) (he : Even n)
    (hR : 0 < R) (hD : R ≤ cutoff n) (A : ℕ → ℝ)
    (hA : ∀ t ∈ Icc R (cutoff n), rawMean n t ≤ A t) :
    (∑ r ∈ Ioc R (cutoff n), conductorWeight n (cutoff n) r * primitivePsiMoment n r) ≤
      ((Real.log n)^2/2) * (A (cutoff n)/(cutoff n) +
        ∑ t ∈ Ico R (cutoff n), A t/((t:ℝ)*(t+1))) := by
  classical
  let D := cutoff n
  let F := rawPrimitiveMoment n
  have hF (r : ℕ) : 0 ≤ F r := sum_nonneg (fun _ _ => norm_nonneg _)
  have hmean {t : ℕ} (ht : t ∈ Icc R D) : ∑ r ∈ Ioc R t, F r ≤ A t := by
    refine le_trans ?_ (hA t ht)
    calc
      _ ≤ ∑ r ∈ Icc 1 t, F r := sum_le_sum_of_subset_of_nonneg (by
        intro r hr; exact mem_Icc.mpr ⟨by have := (mem_Ioc.mp hr).1; omega,(mem_Ioc.mp hr).2⟩)
        (fun r _ _ => hF _)
      _ ≤ _ := by
        apply sum_le_sum
        intro r hr
        have hr0 := (mem_Icc.mp hr).1
        have hphi : (0:ℝ)<r.totient := by exact_mod_cast Nat.totient_pos.mpr hr0
        have hdiv : 1 ≤ (r:ℝ)/r.totient := by
          apply (le_div_iff₀ hphi).mpr
          simpa using (by exact_mod_cast Nat.totient_le r : (r.totient:ℝ) ≤ r)
        exact le_mul_of_one_le_left (hF _) hdiv
  calc
    _ ≤ ∑ r ∈ Ioc R D, ((Real.log n)^2/2) * (F r/r) := by
      apply sum_le_sum
      intro r hr
      have hr0 := (mem_Ioc.mp hr).1
      rw [nonprincipal_primitive_mean (by omega) n]
      have hW := conductor_weight_at_cutoff hn he r
      push_cast at hW
      have hrp : (0:ℝ)<r := by exact_mod_cast (by omega : 0<r)
      have h := mul_le_mul_of_nonneg_right hW (hF r)
      dsimp [D,F] at *
      field_simp [hrp.ne']
      nlinarith
    _ = ((Real.log n)^2/2) * ((∑ r ∈ Ioc R D, F r) / D +
        ∑ t ∈ Ico R D, (∑ r ∈ Ioc R t, F r)/((t:ℝ)*(t+1))) := by
      rw [← mul_sum, partial_reciprocal_sum F hR hD]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add
      · exact div_le_div_of_nonneg_right (hmean (mem_Icc.mpr ⟨hD,le_rfl⟩)) (by positivity)
      · apply sum_le_sum
        intro t ht
        exact div_le_div_of_nonneg_right (hmean (mem_Icc.mpr ⟨(mem_Ico.mp ht).1,(mem_Ico.mp ht).2.le⟩)) (by positivity)

/-- The four powers in the usual explicit primitive large sieve bound. -/
def meanEnvelope (a b c e t : ℝ) : ℝ := a + b*t + c*t^2 + e*t*Real.sqrt t

private def potential (a b c e t : ℝ) : ℝ :=
  -a/t + b*Real.log t + c*t + 2*e*Real.sqrt t

private lemma envelope_step {a b c e t : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e)
    (ht : 0 < t) : meanEnvelope a b c e t/(t*(t+1)) ≤
      potential a b c e (t+1) - potential a b c e t := by
  have hp : 0 < t+1 := by linarith
  have hlog : 1/(t+1) ≤ Real.log (t+1) - Real.log t := by
    have h := Real.log_le_sub_one_of_pos (div_pos ht hp)
    rw [Real.log_div ht.ne' hp.ne',show t/(t+1)-1 = -(1/(t+1)) by field_simp; ring] at h
    linarith
  have hs := Real.sqrt_le_sqrt (show t ≤ t+1 by linarith)
  have hdiff : (Real.sqrt (t+1)-Real.sqrt t)*(Real.sqrt (t+1)+Real.sqrt t) = 1 := by
    nlinarith [Real.sq_sqrt hp.le, Real.sq_sqrt ht.le]
  have hroot : Real.sqrt t/(t+1) ≤ 2*(Real.sqrt (t+1)-Real.sqrt t) := by
    apply (div_le_iff₀ hp).mpr
    have hz : 0 < Real.sqrt (t+1)+Real.sqrt t := add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hp) (Real.sqrt_nonneg _)
    apply le_of_mul_le_mul_right (a := Real.sqrt (t+1)+Real.sqrt t) _ hz
    calc
      _ ≤ 2*(t+1) := by nlinarith [Real.sq_sqrt hp.le, Real.sq_sqrt ht.le,
        mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (t+1))]
      _ = _ := by rw [show 2*(Real.sqrt (t+1)-Real.sqrt t)*(t+1)*(Real.sqrt (t+1)+Real.sqrt t) =
        2*(t+1)*((Real.sqrt (t+1)-Real.sqrt t)*(Real.sqrt (t+1)+Real.sqrt t)) by ring, hdiff]; ring
  have hc' : t/(t+1) ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  have hconst : a/(t*(t+1)) = a/t - a/(t+1) := by field_simp; ring
  have hpieces : meanEnvelope a b c e t/(t*(t+1)) = a/(t*(t+1)) + b*(1/(t+1)) +
      c*(t/(t+1)) + e*(Real.sqrt t/(t+1)) := by unfold meanEnvelope; field_simp
  rw [hpieces,hconst,potential,potential]
  calc
    _ ≤ a/t-a/(t+1) + b*(Real.log (t+1)-Real.log t) + c*1 +
        e*(2*(Real.sqrt (t+1)-Real.sqrt t)) := by gcongr
    _ = _ := by ring

theorem reciprocal_envelope {a b c e : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e)
    {R D : ℕ} (hR : 0 < R) (hD : R ≤ D) :
    meanEnvelope a b c e D / D + (∑ t ∈ Ico R D, meanEnvelope a b c e t / ((t:ℝ)*(t+1))) ≤
      a/R + b*(1+Real.log ((D:ℝ)/R)) + c*(2*D-R) + e*(3*Real.sqrt D-2*Real.sqrt R) := by
  have hsum : (∑ t ∈ Ico R D, meanEnvelope a b c e t / ((t:ℝ)*(t+1))) ≤
      potential a b c e D - potential a b c e R := by
    induction D, hD using Nat.le_induction with
    | base => simp
    | succ t ht ih =>
      rw [sum_Ico_succ_top ht, Nat.cast_succ]
      have htp : (0:ℝ) < t := by exact_mod_cast (by omega : 0<t)
      linarith [envelope_step (a:=a) hb hc he htp]
  have hRp : (0:ℝ)<R := by exact_mod_cast hR
  have hDp : (0:ℝ)<D := by exact_mod_cast (by omega : 0<D)
  calc
    _ ≤ meanEnvelope a b c e D / D + (potential a b c e D - potential a b c e R) :=
      add_le_add_right hsum _
    _ = _ := by
      rw [Real.log_div hDp.ne' hRp.ne']
      unfold meanEnvelope potential
      field_simp
      ring

/-- A four-term bound for the raw primitive mean immediately controls the
large-conductor subtotal. Numerical constants from an analytic theorem enter
only through a, b, c and e. -/
theorem large_conductor_envelope {a b c e : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (he' : 0 ≤ e)
    {n R : ℕ} (hn : 1000000 < n) (he : Even n) (hR : 0 < R) (hD : R ≤ cutoff n)
    (hA : ∀ t ∈ Icc R (cutoff n), rawMean n t ≤ meanEnvelope a b c e t) :
    let D := cutoff n
    (∑ r ∈ Ioc R D, conductorWeight n D r * primitivePsiMoment n r) ≤
      ((Real.log n)^2/2) * (a/R + b*(1+Real.log ((D:ℝ)/R)) + c*(2*D-R) +
        e*(3*Real.sqrt D-2*Real.sqrt R)) := by
  dsimp only
  exact (primitive_large_conductor_bound hn he hR hD _ hA).trans
    (mul_le_mul_of_nonneg_left (reciprocal_envelope hb hc he' hR hD) (by positivity))

#print axioms large_conductor_envelope
#print axioms partial_reciprocal_sum
#print axioms primitive_large_conductor_bound
end
end GoldbachConductor
