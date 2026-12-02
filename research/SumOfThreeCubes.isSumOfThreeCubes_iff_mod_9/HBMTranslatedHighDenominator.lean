import HBMTranslatedFrequencyReduction
import HBMTranslatedReducedWeight

/-! Unconditional dyadic bound for the part of the Type II Fourier energy
(2004), equation (5.3), whose reduced frequencies have denominator Q to 2Q.
The factor τ(n) allows all ordered factorizations n=d₁d₂. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHighDenominator
open Finset HBMTranslatedFareyCluster HBMTranslatedRationalLargeSieve
  HBMTranslatedGridParseval HBMTranslatedFrequencyReduction HBMTranslatedReducedWeight

/-- The first coordinate of the input row stores n; the phase uses cn. -/
def frequency (c : ℕ) (w : Row) : Row := (c*w.1,w.2)

def cap (Q : ℕ) := (Icc Q (2*Q)).sup (fun q : ℕ => q.divisors.card)

theorem fiber {c N : ℕ} (cp : 0<c) (np : 0<N) (B : ℕ) (T : Finset Row)
    (valid : ∀ w∈T,N<w.1 ∧ w.1≤B) (u : Row) (up : 0<u.1) :
    (∑ w ∈ T.filter (fun z => reduce (frequency c z)=u),(w.1.divisors.card:ℝ)/(w.1:ℝ)^2) ≤
      (5:ℝ)*c*(u.1.divisors.card:ℝ)*(HBMTranslatedReducedWeight.harmonic (c*B)+1)/(u.1*N) := by
  classical
  let r (w : Row) := reduce (frequency c w)
  let f (n : ℕ) := (n.divisors.card:ℝ)/(n:ℝ)^2
  have hp (w) (hw : w∈T) : 0<(frequency c w).1 := Nat.mul_pos cp (np.trans (valid _ hw).1)
  let sub := T.filter fun w => r w=u
  let I := (Ioc N B).filter fun n => u.1∣c*n
  have inI {w} (hw : w∈sub) : w.1∈I := by
    obtain ⟨h,e⟩ := mem_filter.1 hw
    exact mem_filter.2 ⟨mem_Ioc.2 ⟨(valid _ h).1,(valid _ h).2⟩,
      e ▸ (den_dvd (frequency c w))⟩
  have inject : Set.InjOn Prod.fst (sub:Set Row) := by
    intro w hw v hv eq
    have e := unique_at_den (v:=frequency c v) (hp w (mem_filter.1 hw).1) (congrArg (fun n => c*n) eq)
      ((mem_filter.1 hw).2.trans (mem_filter.1 hv).2.symm)
    have e2 := congrArg (fun z : Row => z.2) e
    exact Prod.ext eq e2
  have step : (∑ w ∈ sub,f w.1)≤∑ n ∈ I,f n := by
    rw [←sum_image inject]
    apply sum_le_sum_of_subset_of_nonneg
    · intro n hn
      obtain ⟨w,hw,rfl⟩ := mem_image.1 hn
      exact inI hw
    · intros;dsimp [f];positivity
  exact step.trans (fixed_modulus cp up np B)

theorem dyadic {S Q c N : ℕ} [NeZero S] (qp : 0<Q) (cp : 0<c) (np : 0<N)
    (B : ℕ) (T : Finset Row) (valid : ∀ w∈T,N<w.1 ∧ w.1≤B ∧ ∀ i,w.2 i<c*w.1)
    (region : ∀ w∈T,Q≤(reduce (frequency c w)).1 ∧ (reduce (frequency c w)).1≤2*Q)
    (a : Grid S 3→ℂ) :
    (∑ w ∈ T,(w.1.divisors.card:ℝ)/(w.1:ℝ)^2*‖∑ x,a x*phase (frequency c w) x‖^2) ≤
      ((5:ℝ)*c*(cap Q:ℝ)*(HBMTranslatedReducedWeight.harmonic (c*B)+1)/(Q*N))*
      ((1+2*Real.pi)^6*((S:ℝ)^3+144*Q^2*S^2+9216*Q^4)*∑ x,‖a x‖^2) := by
  classical
  let r (w : Row) := reduce (frequency c w)
  let out := T.image r
  let E (u : Row) := ‖∑ x,a x*phase u x‖^2
  let f (n : ℕ) := (n.divisors.card:ℝ)/(n:ℝ)^2
  let A := (5:ℝ)*c*(cap Q:ℝ)*(HBMTranslatedReducedWeight.harmonic (c*B)+1)/(Q*N)
  have hp (w) (hw : w∈T) : 0<(frequency c w).1 := Nat.mul_pos cp (np.trans (valid _ hw).1)
  have ee (w) (hw : w∈T) : E (frequency c w)=E (r w) := by
    dsimp only [E,r]
    simp_rw [phase_reduce (hp w hw)]
  have key (u) (hu : u∈out) : Q≤u.1 ∧ u.1≤2*Q := by
    obtain ⟨w,hw,rfl⟩ := mem_image.1 hu
    exact region _ hw
  have red (u) (hu : u∈out) : Reduced u := by
    obtain ⟨w,hw,rfl⟩ := mem_image.1 hu
    exact reduced (hp w hw)
  have small (u) (hu : u∈out) (i) : u.2 i<u.1 := by
    obtain ⟨w,hw,rfl⟩ := mem_image.1 hu
    exact reduced_lt (valid _ hw).2.2 i
  have group (u) (hu : u∈out) :
      (∑ w ∈ T.filter (fun w => r w=u),f w.1)≤A := by
    apply (fiber cp np B T (fun w hw => ⟨(valid w hw).1,(valid w hw).2.1⟩) u (qp.trans_le (key u hu).1)).trans
    have uc : (u.1.divisors.card:ℝ)≤cap Q := by
      exact_mod_cast le_sup (f:=fun v : ℕ => v.divisors.card) (mem_Icc.2 (key u hu))
    have pr : (0:ℝ)<Q*N := by exact_mod_cast Nat.mul_pos qp np
    have h := harmonic_nonneg (c*B)
    dsimp only [A]
    apply div_le_div₀ (by positivity) _ pr _
    · gcongr
    · exact_mod_cast Nat.mul_le_mul_right N (key u hu).1
  have ap : 0≤A := by dsimp only [A]; have := harmonic_nonneg (c*B); positivity
  have spec := large_sieve_shape qp out key red small a
  calc
    _ = ∑ w ∈ T,f w.1*E (r w) := sum_congr rfl (fun w hw => congrArg (fun v => f w.1*v) (ee w hw))
    _ = ∑ u ∈ out,(∑ w ∈ T.filter (fun w => r w=u),f w.1)*E u := by
      rw [←sum_fiberwise_of_maps_to (t:=out) (fun w (hw : w∈T) => mem_image_of_mem r hw)]
      apply sum_congr rfl
      intro u _
      rw [sum_mul]
      exact sum_congr rfl (fun w hw => by rw [(mem_filter.1 hw).2])
    _ ≤ ∑ u ∈ out,A*E u := sum_le_sum (fun u hu => mul_le_mul_of_nonneg_right (group u hu) (sq_nonneg _))
    _ = A*∑ u : out,E u.val := by rw [←mul_sum,Finset.sum_coe_sort]
    _ ≤ _ := mul_le_mul_of_nonneg_left spec ap

#print axioms dyadic
end ThreeCubesResearch.HBMTranslatedHighDenominator
