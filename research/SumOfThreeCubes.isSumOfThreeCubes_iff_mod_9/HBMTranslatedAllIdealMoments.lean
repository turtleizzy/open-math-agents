import HBMTranslatedIdealMoment

/-! Uniform logarithmic moments of every fixed power of the divisor count
of nonzero integral ideals. The exponent follows from the convolution
τ(I)^(k+1) ≤ (τ^k * τ^k)(I). -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedAllIdealMoments
open Finset NumberField HBMTranslatedIdealCounting HBMTranslatedIdealRefinement
open scoped nonZeroDivisors
variable (K : Type*) [Field K] [NumberField K]

theorem tau_mul (I J : NZ K) : (divs K (I*J)).card≤(divs K I).card*(divs K J).card := by
  classical
  let f (v : NZ K × NZ K) := v.1*v.2
  have cover : divs K (I*J)⊆(divs K I ×ˢ divs K J).image f := by
    intro w hw
    have d : w.val∣I.val*J.val := (mem_divs K _ _).1 hw
    obtain ⟨a,b,ha,hb,e⟩ := exists_dvd_and_dvd_of_dvd_mul d
    have nz {a : Ideal (𝓞 K)} (I : NZ K) (ad : a∣I.val) : a≠0 := by
      rintro rfl;exact nonZeroDivisors.coe_ne_zero I (zero_dvd_iff.1 ad)
    let A : NZ K := ⟨a,mem_nonZeroDivisors_iff_ne_zero.2 (nz I ha)⟩
    let B : NZ K := ⟨b,mem_nonZeroDivisors_iff_ne_zero.2 (nz J hb)⟩
    exact mem_image.2 ⟨(A,B),mem_product.2 ⟨(mem_divs K I A).2 ha,(mem_divs K J B).2 hb⟩,Subtype.ext e.symm⟩
  exact (card_le_card cover).trans (card_image_le.trans_eq (card_product _ _))

def harmonic (V k : ℕ) : ℝ := ∑ I ∈ below K V,((divs K I).card:ℝ)^k/norm K I

private theorem factors {V : ℕ} {I : NZ K} (hi : I∈below K V) :
    (divs K I).card ≤ (((below K V)×ˢ(below K V)).filter (fun ab : NZ K×NZ K => ab.1*ab.2=I)).card := by
  classical
  let F := ((below K V)×ˢ(below K V)).filter (fun ab : NZ K×NZ K => ab.1*ab.2=I)
  have inc : divs K I⊆F.image Prod.fst := by
    intro J hj
    obtain ⟨d,eq⟩ := (mem_divs K I J).1 hj
    have dn : d≠0 := by rintro rfl;exact nonZeroDivisors.coe_ne_zero I (by simpa using eq)
    let D : NZ K := ⟨d,mem_nonZeroDivisors_iff_ne_zero.2 dn⟩
    have e : J*D=I := Subtype.ext eq.symm
    have v := (mem_below I).1 hi
    rw [←e,HBMTranslatedIdealRefinement.norm_mul] at v
    have j := Nat.le_mul_of_pos_right (norm K J) (positive D)
    have d := Nat.le_mul_of_pos_left (norm K D) (positive J)
    exact mem_image.2 ⟨(J,D),mem_filter.2 ⟨mem_product.2 ⟨(mem_below J).2 (j.trans v),(mem_below D).2 (d.trans v)⟩,e⟩,rfl⟩
  exact (card_le_card inc).trans card_image_le

theorem step (V k : ℕ) : harmonic K V (k+1)≤(harmonic K V k)^2 := by
  classical
  let L := below K V
  let P := L×ˢL
  let f (I : NZ K) := ((divs K I).card:ℝ)^k/norm K I
  have pos (I) : 0≤f I := by dsimp [f];positivity
  have each (I : NZ K) (hi : I∈L) :
      ((divs K I).card:ℝ)^(k+1)/norm K I≤∑ p ∈ P,if p.1*p.2=I then f p.1*f p.2 else 0 := by
    let F := P.filter fun p => p.1*p.2=I
    have cnt : ((divs K I).card:ℝ)≤F.card := by exact_mod_cast factors K hi
    have fact (p : NZ K×NZ K) (hp : p∈F) : f I≤f p.1*f p.2 := by
      rw [←(mem_filter.1 hp).2]
      dsimp only [f]
      rw [HBMTranslatedIdealRefinement.norm_mul,Nat.cast_mul,div_mul_div_comm,←mul_pow]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply pow_le_pow_left₀ (Nat.cast_nonneg _)
      exact_mod_cast tau_mul K p.1 p.2
    rw [←sum_filter]
    calc
      _ = ((divs K I).card:ℝ)*f I := by dsimp [f];ring
      _ ≤ (F.card:ℝ)*f I := mul_le_mul_of_nonneg_right cnt (pos _)
      _ = ∑ _p ∈ F,f I := by simp
      _ ≤ _ := sum_le_sum fact
  calc
    _ ≤ ∑ I ∈ L,∑ p ∈ P,if p.1*p.2=I then f p.1*f p.2 else 0 := sum_le_sum each
    _ = ∑ p ∈ P,∑ I ∈ L, if p.1*p.2=I then f p.1*f p.2 else 0 := sum_comm
    _ ≤ ∑ p ∈ P,f p.1*f p.2 := by
      apply sum_le_sum
      intro p hp
      by_cases h : p.1*p.2∈L <;> simp [h,mul_nonneg (pos _) (pos _)]
    _ = _ := by rw [sq,show harmonic K V k=∑ I ∈ L,f I from rfl,sum_mul_sum];dsimp only [P];rw [sum_product]

theorem power_bound (V k : ℕ) : harmonic K V k≤(harmonic K V 0)^(2^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    apply (step K V k).trans
    rw [show 2^(k+1)=2^k*2 by ring,pow_mul];apply pow_le_pow_left₀ _ ih
    dsimp only [harmonic];positivity

theorem moments : ∃ C : ℝ,0≤C ∧ ∀ V k : ℕ,
    harmonic K V k≤(C*((Nat.log 2 V:ℝ)+1))^(2^k) := by
  obtain ⟨C,cp,cnt⟩ := counting K
  refine ⟨2*C,by positivity,fun V k => (power_bound K V k).trans ?_⟩
  apply pow_le_pow_left₀
  · dsimp only [harmonic];positivity
  · simpa [harmonic] using HBMTranslatedIdealHarmonic.reciprocal K C cnt V

#print axioms moments
end ThreeCubesResearch.HBMTranslatedAllIdealMoments
