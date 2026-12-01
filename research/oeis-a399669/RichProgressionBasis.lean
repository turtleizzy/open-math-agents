import RichAdditiveBasis

namespace A399669.AdditiveBasis
open Finset Filter Real Topology
open scoped Classical
noncomputable section

/-- Positive lower density, relative to the ambient integers, within every
fixed arithmetic progression of positive modulus. -/
def DenseInClasses (R : Set ℕ) : Prop :=
  ∀ m a : ℕ, 0 < m → ∃ d : ℝ, 0<d ∧ ∀ᶠ X : ℕ in atTop, d*X ≤
    (((Ioc 0 X).filter (fun n => n∈R ∧ n ≡ a [MOD m])).card:ℝ)

/-- Admissible indices after scaling by g and deleting the whole prefix up to B. -/
private def scaledSet (R : Set ℕ) (B g m a : ℕ) : Set ℕ :=
  {n | B<g*n ∧ g*n∈R ∧ n ≡ a [MOD m]}

private theorem scaled_density (R : Set ℕ) (dense : DenseInClasses R)
    (B g m a : ℕ) (hg : 0<g) (hm : 0 < m) :
    ∃ d : ℝ, 0<d ∧ ∀ᶠ X : ℕ in atTop, d*X≤prefixCount (scaledSet R B g m a) X := by
  obtain ⟨d,hd,hbound⟩ := dense (g*m) (g*a) (Nat.mul_pos hg hm)
  let e := d/2
  have he : 0<e := by dsimp [e];positivity
  have ht := (tendsto_const_nhds (x:=e)).pos_mul_atTop he (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨e,he,?_⟩
  filter_upwards [hbound,ht.eventually_ge_atTop (B:ℝ)] with X hb hB
  let Z := (Ioc 0 X).filter fun j => j∈R ∧ j ≡ g*a [MOD g*m]
  let V := Z.filter fun j => B<j
  have hsv : Z ⊆ V ∪ Ioc 0 B := by
    intro j hj
    by_cases h : B<j
    · exact mem_union_left _ (mem_filter.2 ⟨hj,h⟩)
    · exact mem_union_right _ (mem_Ioc.2 ⟨(mem_Ioc.1 (mem_filter.1 hj).1).1,by omega⟩)
  have hdj {j : ℕ} (hj : j∈V) : g∣j := by
    have h := ((mem_filter.1 (mem_filter.1 hj).1).2.2).of_dvd (dvd_mul_right g m)
    exact Nat.modEq_zero_iff_dvd.1 (h.trans (Nat.modEq_zero_iff_dvd.2 (dvd_mul_right g a)))
  have hva : V.card ≤ prefixCount (scaledSet R B g m a) X := by
    apply card_le_card_of_injOn (fun j => j/g)
    · intro j hj
      obtain ⟨hz,hcut⟩ := mem_filter.1 hj
      obtain ⟨hi,hr,hmod⟩ := mem_filter.1 hz
      have heq : g*(j/g)=j := Nat.mul_div_cancel' (hdj hj)
      have hj0 := (mem_Ioc.1 hi).1
      have hdivpos : 0<j/g := by by_contra! h;simp [Nat.eq_zero_of_le_zero h] at heq;omega
      refine mem_filter.2 ⟨mem_Ioc.2 ⟨hdivpos,(Nat.div_le_self _ _).trans (mem_Ioc.1 hi).2⟩,?_⟩
      change B<g*(j/g) ∧ g*(j/g)∈R ∧ j/g ≡ a [MOD m]
      exact ⟨by rwa [heq],by rwa [heq],Nat.ModEq.mul_left_cancel' hg.ne' (by rwa [heq])⟩
    · intro j hj k hk h
      have e1 := Nat.mul_div_cancel' (hdj hj)
      have e2 := Nat.mul_div_cancel' (hdj hk)
      exact e1.symm.trans ((congrArg (g*·) h).trans e2)
  have hcard : (Z.card:ℝ) ≤ (V.card:ℝ)+B := by
    exact_mod_cast (show Z.card≤V.card+B by simpa using (card_le_card hsv).trans (card_union_le V (Ioc 0 B)))
  have hva' : (V.card:ℝ)≤prefixCount (scaledSet R B g m a) X := by exact_mod_cast hva
  change d*X≤Z.card at hb
  change (B:ℝ)≤e*X at hB
  dsimp [e] at hB ⊢
  linarith

private theorem scaled_member (R : Set ℕ) (dense : DenseInClasses R) (B g m a : ℕ)
    (hg : 0<g) (hm : 0 < m) :
    ∃ u : ℕ, 0<u ∧ u∈scaledSet R B g m a := by
  obtain ⟨d,hd,h⟩ := scaled_density R dense B g m a hg hm
  obtain ⟨X,hX,hpos⟩ := (h.and (eventually_gt_atTop (0:ℕ))).exists
  have hcard := (mul_pos hd (show 0<(X:ℝ) by exact_mod_cast hpos)).trans_le hX
  obtain ⟨r,hr⟩ := card_pos.1 (Nat.cast_pos.1 hcard)
  exact ⟨r,(mem_Ioc.1 (mem_filter.1 hr).1).1,(mem_filter.1 hr).2⟩

/-- Any sum from one index class is divisible by the gcd of its residue and
modulus, including sums below the eventual representability threshold. -/
theorem class_gcd_dvd_list_sum (m a : ℕ) {l : List ℕ} (hl : ∀x∈l,x ≡ a [MOD m]) :
    a.gcd m ∣ l.sum := List.dvd_sum (fun x hx => Nat.modEq_zero_iff_dvd.1
      (((hl x hx).of_dvd (Nat.gcd_dvd_right a m)).trans (Nat.modEq_zero_iff_dvd.2 (Nat.gcd_dvd_left a m))))

/-- Complete arithmetic-progression classification. For each fixed class and
arbitrary lower cutoff, bounded sums of genuinely rich indices eventually
represent exactly the multiples of gcd(a,m). -/
theorem progression_basis_of_density (R : Set ℕ) (dense : DenseInClasses R) (m a B : ℕ) (hm : 0 < m) :
    ∃ h M : ℕ, ∀ n : ℕ, M≤n →
      (a.gcd m ∣ n ↔ ∃ l : List ℕ, l.length≤h ∧
        (∀ j∈l,B<j ∧ j ≡ a [MOD m] ∧ j∈R) ∧ l.sum=n) := by
  let g := a.gcd m
  let a' := a/g
  let m' := m/g
  have hg : 0<g := Nat.gcd_pos_of_pos_right _ hm
  have ham : g*a'=a := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have hmm : g*m'=m := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have hm' : 0 < m' := by by_contra! h;simp [Nat.eq_zero_of_le_zero h] at hmm;omega
  have hcop : a'.Coprime m' := Nat.coprime_div_gcd_div_gcd hg
  let S := scaledSet R B g m' a'
  obtain ⟨r,hr,hrS⟩ := scaled_member R dense B g m' a' hg hm'
  have hrc : r.Coprime m' := hrS.2.2.gcd_eq.trans hcop
  let z := Nat.chineseRemainder hrc.symm a' 1
  obtain ⟨s,hs,hsS⟩ := scaled_member R dense B g (m'*r) z hg (Nat.mul_pos hm' hr)
  have hsr := (hsS.2.2.of_dvd (dvd_mul_left r m')).trans z.property.2
  obtain ⟨u,hu⟩ := (Nat.modEq_iff_dvd' hs).1 hsr.symm
  have hsR : s∈S := ⟨hsS.1,hsS.2.1,(hsS.2.2.of_dvd (dvd_mul_right m' r)).trans z.property.1⟩
  have hut : r*u+1∈S := by rwa [show r*u+1=s by omega]
  obtain ⟨d,hd,hden⟩ := scaled_density R dense B g m' a' hg hm'
  obtain ⟨h,M,hbasis⟩ := bounded_basis_of_residue_one hd hden r u hrS hut
  refine ⟨h,g*M,?_⟩
  intro n hn
  constructor
  · intro hdn
    have heq : g*(n/g)=n := Nat.mul_div_cancel' hdn
    obtain ⟨s,hlen,hmem,hsum⟩ := hbasis (n/g) ((Nat.le_div_iff_mul_le hg).2 (by rwa [Nat.mul_comm]))
    refine ⟨s.map (g*·),by simpa,?_,?_⟩
    · intro j hj
      obtain ⟨x,hx,rfl⟩ := List.mem_map.1 hj
      have hxS := hmem x hx
      have hmod := hxS.2.2.mul_left' g
      rw [ham,hmm] at hmod
      exact ⟨hxS.1,hmod,hxS.2.1⟩
    · have he : (s.map (g*·)).sum=g*s.sum := by simpa using List.sum_map_mul_left s id g
      rwa [he,hsum]
  · rintro ⟨l,_,hl,rfl⟩
    exact class_gcd_dvd_list_sum m a (fun x hx => (hl x hx).2.1)

/-- Every sum from a single class is subject only to its gcd obstruction,
even after deleting an arbitrary prefix and imposing a richness threshold. -/
theorem rich_progression_basis (L m a B : ℕ) (hm : 0 < m) (A : ℝ) (hA : 0≤A) :
    ∃ h M : ℕ, ∀ n : ℕ, M≤n →
      (a.gcd m ∣ n ↔ ∃ l : List ℕ, l.length≤h ∧
        (∀ j∈l,B<j ∧ j ≡ a [MOD m] ∧ L<j ∧ A*j/(log j)^2 < ((newAcross L j).card:ℝ)) ∧ l.sum=n) :=
  progression_basis_of_density (richIndices L A)
    (fun m a hm => rich_indices_density L m a hm A hA) m a B hm

/-- The same classification for the literal OEIS A399669 count. -/
theorem source_rich_progression_basis (m a B : ℕ) (hm : 0 < m) (A : ℝ) (hA : 0≤A) :
    ∃ h M : ℕ, ∀ n : ℕ, M≤n →
      (a.gcd m ∣ n ↔ ∃ l : List ℕ, l.length≤h ∧ (∀ j∈l,B<j ∧ j ≡ a [MOD m] ∧ 1<j ∧
        A*j/(log j)^2 < (((range (2*j)).filter fun p => p.Prime ∧ ¬(2*j-p).Prime ∧ (2*j+2-p).Prime).card:ℝ))
        ∧ l.sum=n) := by
  simpa only [newAcross_one,counts] using rich_progression_basis 1 m a B hm A hA

end
end A399669.AdditiveBasis
#print axioms A399669.AdditiveBasis.progression_basis_of_density
#print axioms A399669.AdditiveBasis.class_gcd_dvd_list_sum
#print axioms A399669.AdditiveBasis.rich_progression_basis
#print axioms A399669.AdditiveBasis.source_rich_progression_basis
