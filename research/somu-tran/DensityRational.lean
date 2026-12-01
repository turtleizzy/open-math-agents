import DensitySeedTransfer
import DensityPeriodicApprox

namespace SomuTran.Density
open Filter Topology

lemma sqrt_count_negligible {R : ℕ → Prop} {C : ℕ}
    (H : ∀ X, propCount R X ≤ C*(X.sqrt+1)) :
    Tendsto (fun X : ℕ => (propCount R X:ℝ)/X) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro c hc
    exact Eventually.of_forall fun X => hc.trans_le (by positivity)
  · intro c hc
    obtain ⟨K,hK⟩ := exists_nat_gt (2*(C:ℝ)/c)
    filter_upwards [eventually_ge_atTop ((K+1)^2)] with X hX
    have hu : K+1 ≤ X.sqrt := Nat.le_sqrt'.2 hX
    have hu0 : 0 < (X.sqrt:ℝ) := by exact_mod_cast (show 0 < X.sqrt by omega)
    have hu1 : 1 ≤ (X.sqrt:ℝ) := by exact_mod_cast (show 1 ≤ X.sqrt by omega)
    have hx : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by nlinarith)
    have h2C : 2*(C:ℝ) < (X.sqrt:ℝ)*c := (div_lt_iff₀ hc).1
      (hK.trans_le (by exact_mod_cast (show K ≤ X.sqrt by omega)))
    have hsq : (X.sqrt:ℝ)*(X.sqrt:ℝ) ≤ X := by exact_mod_cast Nat.sqrt_le X
    have hfin : (propCount R X:ℝ) ≤ C*((X.sqrt:ℝ)+1) := by exact_mod_cast H X
    apply (div_lt_iff₀ hx).2
    nlinarith [mul_lt_mul_of_pos_right h2C hu0,mul_le_mul_of_nonneg_left hsq hc.le,
      mul_nonneg (by positivity : 0 ≤ (C:ℝ)) (sub_nonneg.2 hu1)]

lemma negligible_complement {P : ℕ → Prop}
    (H : Tendsto (fun X : ℕ => (propCount P X:ℝ)/X) atTop (𝓝 1)) :
    Tendsto (fun X : ℕ => (propCount (fun n => ¬P n) X:ℝ)/X) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x:=1) (f:=atTop (α:=ℕ))).sub H
  rw [sub_self] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with X hX
  have hx : 0 < (X:ℝ) := by exact_mod_cast hX
  have hsum : (propCount P X:ℝ)+(propCount (fun n => ¬P n) X:ℝ)=X := by exact_mod_cast propCount_compl P X
  change 1-(propCount P X:ℝ)/X=(propCount (fun n => ¬P n) X:ℝ)/X
  apply (sub_eq_iff_eq_add).2
  rw [←add_div,add_comm,hsum,div_self hx.ne']

private lemma negligible_symmetric {P R : ℕ → Prop}
    (hi : Tendsto (fun X : ℕ => (propCount (fun n => ¬(P n → R n)) X:ℝ)/X) atTop (𝓝 0))
    (ho : Tendsto (fun X : ℕ => (propCount (fun n => R n ∧ ¬P n) X:ℝ)/X) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => (propCount (fun n => ¬(R n ↔ P n)) X:ℝ)/X) atTop (𝓝 0) := by
  classical
  have h := hi.add ho
  rw [zero_add] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun X => by positivity)
  intro X
  change _ ≤ _ / (X:ℝ) + _ / X
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (show propCount (fun n => ¬(R n ↔ P n)) X ≤
    propCount (fun n => ¬(P n → R n)) X+propCount (fun n => R n ∧ ¬P n) X by
    rw [propCount_eq,propCount_eq,propCount_eq]
    apply (Finset.card_le_card (t:=
      ((Finset.range X).filter fun n => ¬(P n → R n)) ∪
      ((Finset.range X).filter fun n => R n ∧ ¬P n)) ?_).trans (Finset.card_union_le ..)
    intro n hn
    obtain ⟨hX,hbad⟩ := Finset.mem_filter.1 hn
    by_cases hp : P n
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hX,fun hr => hbad ⟨fun _ => hp,hr⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hX,by tauto⟩))

/-- For any prime dividing the quadratic coefficient, the density is exactly the fraction
of the finite seed period covered by the ordinary polygonal congruences. -/
theorem density_by_prime_seed {s a b ℓ K : ℕ} (hs : 4 ≤ s) (hA : s-2=2*a) (hB : s-4=2*b)
    (hab : a=b+1) (pl : ℓ.Prime) (hla : ℓ ∣ a) (hK : 1 ≤ K) :
    Tendsto (fun X : ℕ => (propCount (ManyRepresentations s K) X:ℝ)/X) atTop
      (𝓝 ((seedRows s ℓ).card/(seedPeriod ℓ:ℝ))) := by
  apply density_of_periodic_with_negligible_errors (seedPeriod_pos ℓ) _ (Finset.filter_subset ..)
  apply negligible_symmetric
  · exact negligible_complement (almost_all_seeded hs hA hB hab pl hla K)
  · exact sqrt_count_negligible (large_outside_seed_count hs hA hB hab pl hK)

/-- Computable numerator and denominator. For odd polygonal orders the density is one.
For an even order we use the least prime factor of half of s−2. -/
def densityFraction (s : ℕ) : ℕ × ℕ :=
  if s%2=1 then (1,1)
  else
    let ℓ := ((s-2)/2).minFac
    ((seedRows s ℓ).card, seedPeriod ℓ)

theorem densityFraction_denominator_pos (s : ℕ) : 0 < (densityFraction s).2 := by
  unfold densityFraction
  split
  · decide
  · exact seedPeriod_pos _

/-- For every order greater than four and every positive fixed multiplicity, the density exists.
The same computable rational number works for all these multiplicities. -/
theorem multiplicity_density_rational {s K : ℕ} (hs : 5 ≤ s) (hK : 1 ≤ K) :
    Tendsto (fun X : ℕ => (propCount (ManyRepresentations s K) X:ℝ)/X) atTop
      (𝓝 ((densityFraction s).1/( (densityFraction s).2:ℝ))) := by
  unfold densityFraction
  split
  · rename_i ho
    simpa using multiplicity_density_one (by omega : 4 ≤ s) (by omega) (by omega) K
  · rename_i he
    let a := (s-2)/2
    let b := (s-4)/2
    have hs' : 4 ≤ s := by omega
    have hA : s-2=2*a := by dsimp [a];omega
    have hB : s-4=2*b := by dsimp [b];omega
    have hab : a=b+1 := by dsimp [a,b];omega
    have ha : a ≠ 1 := by dsimp [a];omega
    exact density_by_prime_seed hs' hA hB hab (Nat.minFac_prime ha) a.minFac_dvd hK

/-- The ordinary positive representability counting function has this same density. -/
theorem representation_density_rational {s : ℕ} (hs : 5 ≤ s) :
    Tendsto (fun X : ℕ => ((representedBelow s X).card:ℝ)/X) atTop
      (𝓝 ((densityFraction s).1/((densityFraction s).2:ℝ))) := by
  have he : ManyRepresentations s 1=Represented s := by
    funext n
    apply propext
    constructor
    · rintro ⟨S,hS,hw⟩
      obtain ⟨k,hk⟩ := Finset.card_pos.1 hS
      obtain ⟨p,hp,hpr,he⟩ := hw k hk
      exact ⟨p,k,hp,hpr,he⟩
    · rintro ⟨p,k,hp,hpr,he⟩
      exact ⟨{k},by simp,fun i hi => (Finset.mem_singleton.1 hi) ▸ ⟨p,hp,hpr,he⟩⟩
  have h := multiplicity_density_rational hs (by decide : 1 ≤ 1)
  rw [he] at h
  exact h

end SomuTran.Density

#print axioms SomuTran.Density.density_by_prime_seed
#print axioms SomuTran.Density.multiplicity_density_rational
#print axioms SomuTran.Density.representation_density_rational
