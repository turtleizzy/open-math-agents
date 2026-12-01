import EnergyBox
import PeakCounts

namespace A399669.Energy
open Finset Filter Topology

/-- The ordered triples (p,q,r) in a cube with positive prime fourth form p+q−r. -/
def primeTriples (N : ℕ) := (box N).filter fun t =>
  t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧ t.2.2≤t.1+t.2.1 ∧ (t.1+t.2.1-t.2.2).Prime

/-- Second moment of the new-summand counts across all indices through X. -/
def secondMoment (L X : ℕ) := ∑ n∈range (X+1),(newAcross L n).card^2

theorem secondMoment_le_triples (L X : ℕ) :
    secondMoment L X ≤ (primeTriples (2*X+3)).card := by
  let I := range (X+1)
  let S (n : ℕ) := newAcross L n ×ˢ newAcross L n
  let f (v : (n : ℕ) × ℕ×ℕ) := (v.2.1,2*v.1+2-v.2.1,v.2.2)
  have he : secondMoment L X=(I.sigma S).card := by
    simp [secondMoment,I,S,card_sigma,pow_two]
  rw [he]
  apply Finset.card_le_card_of_injOn f
  · rintro ⟨n,p,r⟩ hv
    obtain ⟨hn,hpr⟩ := mem_sigma.1 hv
    obtain ⟨hp,hr⟩ := mem_product.1 hpr
    obtain ⟨hpR,hp,hq,_⟩ := mem_filter.1 hp
    obtain ⟨hrR,hr,hs,_⟩ := mem_filter.1 hr
    have hnx := mem_range.1 hn
    have hpe := mem_range.1 hpR
    have hre := mem_range.1 hrR
    change n<X+1 at hnx
    change p<2*n at hpe
    change r<2*n at hre
    have he : p+(2*n+2-p)=2*n+2 := by omega
    exact mem_filter.2 ⟨mem_box.2 ⟨by dsimp [f];omega,by dsimp [f];omega,by dsimp [f];omega⟩,
      hp,hq,hr,by dsimp [f];omega,by dsimp [f];rwa [he]⟩
  · rintro ⟨n,p,r⟩ h ⟨n',p',r'⟩ h' he
    have hp := mem_range.1 (mem_filter.1 (mem_product.1 (mem_sigma.1 h).2).1).1
    have hp' := mem_range.1 (mem_filter.1 (mem_product.1 (mem_sigma.1 h').2).1).1
    change p<2*n at hp
    change p'<2*n' at hp'
    obtain ⟨rfl,eq,rfl⟩ : p=p' ∧ 2*n+2-p=2*n'+2-p' ∧ r=r' := by simpa [f] using he
    have : n=n' := by omega
    subst n'
    rfl

/-- Large summands contribute a fixed fraction of the total mass in a class.
Their count and the global second moment control this contribution by Cauchy–Schwarz. -/
theorem rich_second_moment (L m a X : ℕ) {T : ℝ} (hT : 0≤T) :
    ∃ Y : ℝ, 0≤Y ∧ (previousMass L m a L X:ℝ) ≤ (((X/m+1:ℕ):ℝ))*T+Y ∧
      Y^2 ≤ (richAbove L m a X T).card*(secondMoment L X:ℝ) := by
  classical
  let I := (range (X+1)).filter fun n => L<n ∧ n ≡ a [MOD m]
  let G := richAbove L m a X T
  let f (n : ℕ) := ((newAcross L n).card:ℝ)
  have hG : I.filter (fun n => T < f n)=G := by ext n;simp [I,G,richAbove,f,and_assoc]
  have hs := sum_filter_add_sum_filter_not I (fun n => T < f n) f
  rw [hG] at hs
  refine ⟨∑ n∈G,f n,Finset.sum_nonneg (fun n _ => by dsimp [f];positivity),?_,?_⟩
  · have hsmall := sum_le_card_nsmul (I.filter (fun n => ¬T<f n)) f T (fun n hn =>
      le_of_not_gt (mem_filter.1 hn).2)
    have hI : (I.filter (fun n => ¬T<f n)).card≤X/m+1 :=
      (card_le_card (filter_subset ..)).trans (progression_size m a L X)
    rw [nsmul_eq_mul] at hsmall
    have hx : (((I.filter (fun n => ¬T<f n)).card):ℝ)≤((X/m:ℕ):ℝ)+1 := by exact_mod_cast hI
    have := mul_le_mul_of_nonneg_right hx hT
    unfold previousMass
    push_cast
    change ∑ n∈I,f n ≤ _
    linarith only [hs,hsmall,this]
  · apply sq_sum_le_card_mul_sum_sq |>.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold secondMoment
    push_cast
    apply sum_le_sum_of_subset_of_nonneg _ (fun n _ _ => sq_nonneg _)
    exact filter_subset ..

end A399669.Energy
#print axioms A399669.Energy.secondMoment_le_triples
#print axioms A399669.Energy.rich_second_moment
