import DensitySeedRows
import DensitySeedScale
import DensityClassification

namespace SomuTran.Density
open Filter Topology

/-- Deleting all chosen primes up through D loses at most this fixed integer factor. -/
private def loss (D : ℕ) := ∏ p∈Finset.range (D+1),(p+1)

private theorem drop_small {D T : ℕ} (Q : Finset ℕ) (hq : ∀ p∈Q,0 < p)
    (h : T*loss D*(∏ p∈Q,p) ≤ ∏ p∈Q,(p+1)) :
    let F := Q.filter (D < ·)
    T*(∏ p∈F,p) ≤ ∏ p∈F,(p+1) := by
  classical
  let F := Q.filter (D < ·)
  let G := Q.filter (fun p => ¬D<p)
  have hdecomp : (∏ p∈F,(p+1))*(∏ p∈G,(p+1)) = ∏ p∈Q,(p+1) :=
    Finset.prod_filter_mul_prod_filter_not Q (D < ·) _
  have hq' : (∏p∈F,p) ≤ ∏p∈Q,p :=
    Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset ..) (fun p hp _ => hq p hp)
  have hG : (∏p∈G,(p+1)) ≤ loss D :=
    Finset.prod_le_prod_of_subset_of_one_le' (fun p hp => Finset.mem_range.2
      (by have := (Finset.mem_filter.1 hp).2;omega)) (fun p _ _ => Nat.le_add_left 1 p)
  have hpos : 0 < loss D := Finset.prod_pos fun p _ => Nat.zero_lt_succ p
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc
    _ = T*loss D*(∏p∈F,p) := by ring
    _ ≤ T*loss D*(∏p∈Q,p) := by gcongr
    _ ≤ ∏p∈Q,(p+1) := h
    _ = (∏p∈F,(p+1))*(∏p∈G,(p+1)) := hdecomp.symm
    _ ≤ _ := Nat.mul_le_mul_left _ hG

/-- Relative density one on rows with a bounded seed and roots at every dilation power. -/
theorem almost_all_seeded_lifts {s a b ℓ : ℕ} (hs : 4 ≤ s) (hA : s-2=2*a) (hB : s-4=2*b)
    (hab : a=b+1) (pl : ℓ.Prime) (H : ℕ → Prop)
    (hlifts : ∀ n, H n → ∀ j, 1 ≤ Nat.card (Roots a b n (ℓ^j))) (K : ℕ) :
    Tendsto (fun X : ℕ => (propCount (fun n => (H n ∧ n%seedPeriod ℓ ∈ seedRows s ℓ) →
      ManyRepresentations s K n) X:ℝ)/X) atTop (𝓝 1) := by
  classical
  apply density_one_from_periodic
  intro ε hε
  let D := max ℓ ((ℓ-1)^2)
  let T := max (2*s*ℓ^2) K
  have hT : 0 < T := by dsimp [T];have := pl.pos;positivity
  have hLoss : 0 < loss D := Finset.prod_pos fun p _ => Nat.zero_lt_succ p
  obtain ⟨P,W,A,hW,hdiv,hA',hrow⟩ := period_certificates hs ε hε (T*loss D) (Nat.mul_pos hT hLoss)
  let y := 1+D+∑ p∈P,p
  let V := ∏ p∈P,(p+1)
  refine ⟨W,2*s*(ℓ*y*V)^2+1,A,hW,hA',?_⟩
  intro n hn hgood hloc
  obtain ⟨c,hc,k,hk,hkn⟩ := mem_seedRows_mod.1 hloc.2
  obtain ⟨hc0,hsize,hcl,hpr,hσ⟩ := mem_seedList.1 (mem_minimalSeeds.1 hc).1
  let Q := goodSubset s n P
  let F := Q.filter (D < ·)
  have hQ (p) (hp : p∈Q) := mem_goodSubset.1 hp
  have hF (p) (hp : p∈F) := Finset.mem_filter.1 hp
  have hprod : ∏ p∈F,p ≤ V := by
    apply (Finset.prod_le_prod' (s:=F) (f:=fun p : ℕ => p) (g:=fun p => p+1) (by intros;omega)).trans
    refine Finset.prod_le_prod_of_subset_of_one_le' (fun p hp => (hQ p (hF p hp).1).1) ?_
    intros;omega
  have hthreshold : T*loss D*(∏p∈Q,p) ≤ ∏p∈Q,(p+1) := by
    dsimp [Q]
    rw [←goodSubset_periodic (n:=n) hdiv]
    exact hrow _ (Nat.mod_lt _ hW) hgood
  have hroot : 1 ≤ Nat.card (Roots a b n c) := by
    let : NeZero c := ⟨hc0.ne'⟩
    rw [Nat.card_eq_fintype_card]
    apply Fintype.card_pos_iff.2
    refine ⟨⟨(k:ZMod c),?_⟩⟩
    rw [←even_poly_cast hs hA hB hab]
    exact (ZMod.natCast_eq_natCast_iff ..).2 hkn
  have hcy : c ≤ ℓ*y := by
    calc
      c ≤ D := hsize.trans (le_max_right ..)
      _ ≤ y := by dsimp [y];omega
      _ ≤ _ := Nat.le_mul_of_pos_left _ pl.pos
  apply many_of_seed_lifts hs hA hB hab pl (hlifts n hloc.1) hc0 hcl hpr hσ hroot (by dsimp [y];omega) hcy F
  · intro p hp
    obtain ⟨hP,hg⟩ := hQ p (hF p hp).1
    have hlarge := (hF p hp).2
    have hsum := Finset.single_le_sum (f:=fun i:ℕ=>i) (fun i _ => Nat.zero_le i) hP
    refine ⟨hg,by dsimp [y];omega,?_⟩
    have hDc : c ≤ D := hsize.trans (le_max_right ..)
    have hDl : ℓ ≤ D := le_max_left ..
    constructor
    · exact (hg.1.coprime_iff_not_dvd.2 (fun h => (by omega : ¬p ≤ c) (Nat.le_of_dvd hc0 h))).symm
    · exact (Nat.coprime_primes pl hg.1).2 (by omega)
  · exact (by gcongr : 2*s*(ℓ*y*∏p∈F,p)^2 ≤ 2*s*(ℓ*y*V)^2).trans_lt hn
  · exact drop_small Q (fun p hp => (hQ p hp).2.1.pos) hthreshold

/-- Every locally seeded class has relative density one for each fixed multiplicity. -/
theorem almost_all_seeded {s a b ℓ : ℕ} (hs : 4 ≤ s) (hA : s-2=2*a) (hB : s-4=2*b)
    (hab : a=b+1) (pl : ℓ.Prime) (hla : ℓ ∣ a) (K : ℕ) :
    Tendsto (fun X : ℕ => (propCount (fun n => n%seedPeriod ℓ ∈ seedRows s ℓ →
      ManyRepresentations s K n) X:ℝ)/X) atTop (𝓝 1) := by
  simpa using almost_all_seeded_lifts hs hA hB hab pl (fun _ => True)
    (fun n _ j => all_roots_of_dvd hab pl hla n j) K

/-- Bounded practical summands produce only a square-root-sized exceptional set. -/
theorem large_outside_seed_count {s a b ℓ K : ℕ} (hs : 4 ≤ s) (hA : s-2=2*a) (hB : s-4=2*b)
    (hab : a=b+1) (pl : ℓ.Prime) (hK : 1 ≤ K) (X : ℕ) :
    propCount (fun n => ManyRepresentations s K n ∧ n%seedPeriod ℓ ∉ seedRows s ℓ) X ≤
      ℓ*(X.sqrt+1) := by
  classical
  let S := (Finset.range (X.sqrt+1)).product (Finset.range ℓ)
  let f := fun z : ℕ × ℕ => z.2+Nat.polygonalNumber s z.1
  rw [propCount_eq]
  apply (Finset.card_le_card (t:=S.image f) ?_).trans
  · exact Finset.card_image_le.trans ((Finset.card_product ..).le.trans (by simp [mul_comm]))
  intro n hn
  obtain ⟨hX,⟨U,hU,hrep⟩,hno⟩ := Finset.mem_filter.1 hn
  obtain ⟨k,hk⟩ := Finset.card_pos.1 (hK.trans hU)
  obtain ⟨p,hp,hpr,hpk⟩ := hrep k hk
  have hpℓ : p < ℓ-1 := lt_of_not_ge (fun h => hno (seedRow_of_large_practical hs hA hB hab pl h hpr hpk))
  have hlt := Finset.mem_range.1 hX
  have hkX : k ≤ X.sqrt := Nat.le_sqrt'.2 ((square_le_polygonal hs k).trans (by omega))
  exact Finset.mem_image.2 ⟨(k,p),Finset.mem_product.2
    ⟨Finset.mem_range.2 (by omega),Finset.mem_range.2 (by omega)⟩,hpk.symm⟩

end SomuTran.Density

#print axioms SomuTran.Density.almost_all_seeded
#print axioms SomuTran.Density.large_outside_seed_count
