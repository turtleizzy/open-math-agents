import DensityTail

namespace SomuTran.Density

/-- Somu and Tran's practical divisor obstruction, obtained by trying to represent 4. -/
theorem three_or_four_dvd {m : ℕ} (hm : 2 < m) (hpr : Nat.IsPractical m) :
    3 ∣ m ∨ 4 ∣ m := by
  classical
  by_contra! h
  obtain ⟨h3,h4⟩ := h
  have hm4 : 4 ≤ m := by
    by_contra! h
    have he : m=3 := by omega
    exact h3 (he ▸ dvd_rfl)
  obtain ⟨S,hS,hsum⟩ := hpr 4 hm4
  have hsub : S ⊆ ({1,2}:Finset ℕ) := by
    intro d hd
    have hle : d ≤ ∑ i ∈ S,i :=
      Finset.single_le_sum (f:=fun i : ℕ => i) (fun i _ => Nat.zero_le i) hd
    have hp := Nat.pos_of_mem_divisors (hS hd)
    have hdvd := Nat.dvd_of_mem_divisors (hS hd)
    have hn3 : d ≠ 3 := fun he => h3 (he ▸ hdvd)
    have hn4 : d ≠ 4 := fun he => h4 (he ▸ hdvd)
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i : ℕ => i) hsub (by simp)
  norm_num at hle
  omega

private def squareResidue (x : ZMod 12) := x=0 ∨ x=1 ∨ x=4 ∨ x=9

private lemma reduced_quadratics :
    ∀ t k : ZMod 12,
      squareResidue ((6*t+1)*k^2-6*t*k) ∧
      squareResidue ((6*t+5)*k^2-(6*t+4)*k) := by
  unfold squareResidue
  decide +kernel

private lemma ordinary_residue {s : ℕ} (hs : 4 ≤ s) (hb : s%12=0 ∨ s%12=4) (k : ℕ) :
    squareResidue (Nat.polygonalNumber s k : ZMod 12) := by
  rw [← ordinary_eq_polygonalNumber hs]
  obtain h0|h4 := hb
  · obtain ⟨t,rfl⟩ : ∃ t, s=12*t+12 := ⟨(s-12)/12,by omega⟩
    have h := ordinary_even (s:=12*t+12) (a:=6*t+5) (b:=6*t+4) (by omega) (by omega) (by omega) k
    have hh := congrArg (fun z : ℤ => (z:ZMod 12)) h
    push_cast at hh
    rw [hh]
    exact (reduced_quadratics t k).2
  · obtain ⟨t,rfl⟩ : ∃ t, s=12*t+4 := ⟨s/12,by omega⟩
    have h := ordinary_even (s:=12*t+4) (a:=6*t+1) (b:=6*t) (by omega) (by omega) (by omega) k
    have hh := congrArg (fun z : ℤ => (z:ZMod 12)) h
    push_cast at hh
    rw [hh]
    exact (reduced_quadratics t k).1

/-- On both indicated progressions the only possible positive practical summands are 1 and 2. -/
theorem only_small_practicals {s n p k : ℕ} (hs : 4 ≤ s) (hb : s%12=0 ∨ s%12=4)
    (hn : n%12=2 ∨ n%12=11) (hp : 0 < p) (hpr : Nat.IsPractical p)
    (he : n=p+Nat.polygonalNumber s k) : p=1 ∨ p=2 := by
  by_contra! h
  have hpos : 2 < p := by omega
  have hd := three_or_four_dvd hpos hpr
  let t := Nat.polygonalNumber s k
  have hr : t%12=0 ∨ t%12=1 ∨ t%12=4 ∨ t%12=9 := by
    have e (r : ℕ) (h : (t:ZMod 12)=(r:ZMod 12)) : t%12=r%12 :=
      (ZMod.natCast_eq_natCast_iff ..).mp h
    obtain h|h|h|h := ordinary_residue hs hb k
    · exact Or.inl (e 0 h)
    · exact Or.inr (Or.inl (e 1 h))
    · exact Or.inr (Or.inr (Or.inl (e 4 h)))
    · exact Or.inr (Or.inr (Or.inr (e 9 h)))
  change n=p+t at he
  rcases hd with ⟨z,hz⟩|⟨z,hz⟩ <;> omega

/-- Upper bound for every possible index in a representation below a given cutoff. -/
theorem square_le_polygonal {s : ℕ} (hs : 4 ≤ s) (k : ℕ) :
    k^2 ≤ Nat.polygonalNumber s k := by
  cases k with
  | zero => simp
  | succ k =>
    unfold Nat.polygonalNumber
    rw [Nat.add_one_sub_one]
    have hnum : 2*((k+1)*k) ≤ (s-2)*(k+1)*k := by
      rw [←Nat.mul_assoc]
      gcongr
      omega
    have h := Nat.div_le_div_right (c:=2) hnum
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at h
    nlinarith

def Represented (s n : ℕ) : Prop := ∃ p k : ℕ, 0 < p ∧ Nat.IsPractical p ∧ n=p+Nat.polygonalNumber s k

noncomputable def exceptionsBelow (s X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range X).filter fun n => ¬ Represented s n

/-- Explicit count of exceptions through any cutoff, with no asymptotic assumptions. -/
theorem exceptions_lower_bound {s : ℕ} (hs : 4 ≤ s) (hb : s%12=0 ∨ s%12=4) (X : ℕ) :
    2*(X/12) ≤ (exceptionsBelow s X).card + 2*(X.sqrt+1) := by
  classical
  let A := (Finset.range (X/12)).product ({2,11} : Finset ℕ)
  let f := fun z : ℕ × ℕ => 12*z.1+z.2
  let B := (Finset.range (X.sqrt+1)).product ({1,2} : Finset ℕ)
  let g := fun z : ℕ × ℕ => z.2+Nat.polygonalNumber s z.1
  have hf : Set.InjOn f A := by
    rintro ⟨i,a⟩ hi ⟨j,b⟩ hj he
    obtain ⟨_,ha⟩ := Finset.mem_product.mp hi
    obtain ⟨_,hb⟩ := Finset.mem_product.mp hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
    dsimp [f] at he
    exact Prod.ext (by omega) (by omega)
  have hsub : A.image f ⊆ exceptionsBelow s X ∪ B.image g := by
    intro n hn
    obtain ⟨⟨i,r⟩,hA,he⟩ := Finset.mem_image.mp hn
    obtain ⟨hi,hr⟩ := Finset.mem_product.mp hA
    have hix : i < X/12 := Finset.mem_range.mp hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    dsimp [f] at he
    have hnX : n < X := by omega
    have hnres : n%12=2 ∨ n%12=11 := by omega
    apply Finset.mem_union.2
    by_cases hrep : Represented s n
    · obtain ⟨p,k,hp,hpr,hnk⟩ := hrep
      have hpk := only_small_practicals hs hb hnres hp hpr hnk
      have hk : k ≤ X.sqrt := Nat.le_sqrt'.2 ((square_le_polygonal hs k).trans (by omega))
      apply Or.inr
      exact Finset.mem_image.2 ⟨(k,p),Finset.mem_product.2
        ⟨Finset.mem_range.2 (by omega),by simpa only [Finset.mem_insert,Finset.mem_singleton] using hpk⟩,hnk.symm⟩
    · exact Or.inl (Finset.mem_filter.2 ⟨Finset.mem_range.2 hnX,hrep⟩)
  have hA : (A.image f).card = 2*(X/12) := by
    rw [Finset.card_image_of_injOn hf]
    simp [A,Finset.card_product,mul_comm]
  have hB : (B.image g).card ≤ 2*(X.sqrt+1) := by
    apply Finset.card_image_le.trans
    simp [B,Finset.card_product,mul_comm]
  rw [← hA]
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le ..).trans (Nat.add_le_add_left hB _))

open Filter Topology in
/-- The exceptional set has lower natural density at least one sixth in both excluded
families of polygons. The cutoff convention counts $0,…,X-1$. -/
theorem exceptional_lower_density {s : ℕ} (hs : 4 ≤ s) (hb : s%12=0 ∨ s%12=4)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, 1/6-ε ≤ ((exceptionsBelow s X).card:ℝ)/X := by
  obtain ⟨K,hK⟩ := exists_nat_gt (35/ε)
  filter_upwards [eventually_ge_atTop ((K+1)^2)] with X hX
  have hu : K+1 ≤ X.sqrt := Nat.le_sqrt'.2 hX
  have hx : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by nlinarith)
  have hu1 : 1 ≤ (X.sqrt:ℝ) := by exact_mod_cast (show 1 ≤ X.sqrt by omega)
  have hKu : (K:ℝ) ≤ X.sqrt := by exact_mod_cast (show K ≤ X.sqrt by omega)
  have h35 : (35:ℝ) ≤ ε*(X.sqrt:ℝ) := by
    have hh := (div_le_iff₀ hε).1 hK.le
    linarith [mul_le_mul_of_nonneg_left hKu hε.le]
  have hsq : (X.sqrt:ℝ)*(X.sqrt:ℝ) ≤ X := by exact_mod_cast Nat.sqrt_le X
  have herror : 12*(X.sqrt:ℝ)+23 ≤ ε*(X:ℝ) := by
    have hu2 : 0 ≤ (X.sqrt:ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h35 hu2,mul_le_mul_of_nonneg_left hsq hε.le]
  have hfin := exceptions_lower_bound hs hb X
  have hnat : X ≤ 6*(exceptionsBelow s X).card + 12*X.sqrt+23 := by omega
  have hre : (X:ℝ) ≤ 6*((exceptionsBelow s X).card:ℝ)+12*(X.sqrt:ℝ)+23 := by exact_mod_cast hnat
  apply (le_div_iff₀ hx).2
  nlinarith [mul_nonneg hε.le hx.le]

noncomputable def representedBelow (s X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range X).filter (Represented s)

open Filter Topology in
/-- The set represented by a positive practical summand and one ordinary polygonal
number does not have natural density 1 in an excluded family. -/
theorem excluded_not_density_one {s : ℕ} (hs : 4 ≤ s) (hb : s%12=0 ∨ s%12=4) :
    ¬ Tendsto (fun X : ℕ => ((representedBelow s X).card:ℝ)/X) atTop (𝓝 1) := by
  classical
  intro H
  have hrep := H.eventually (lt_mem_nhds (show (11/12:ℝ)<1 by norm_num))
  have hexc := exceptional_lower_density hs hb (show (0:ℝ)<1/24 by norm_num)
  obtain ⟨X,hX,hR,hE⟩ := ((eventually_ge_atTop (1:ℕ)).and (hrep.and hexc)).exists
  have hx : 0 < (X:ℝ) := by exact_mod_cast hX
  have hcount : (representedBelow s X).card+(exceptionsBelow s X).card=X := by
    unfold representedBelow exceptionsBelow
    simpa using Finset.card_filter_add_card_filter_not (s:=Finset.range X) (p:=Represented s)
  have hc : ((representedBelow s X).card:ℝ)+((exceptionsBelow s X).card:ℝ)=(X:ℝ) := by exact_mod_cast hcount
  change (11/12:ℝ) < ((representedBelow s X).card:ℝ)/X at hR
  have hR' := (lt_div_iff₀ hx).1 hR
  have hE' := (le_div_iff₀ hx).1 hE
  linarith

end SomuTran.Density

#print axioms SomuTran.Density.exceptions_lower_bound

#print axioms SomuTran.Density.exceptional_lower_density
#print axioms SomuTran.Density.excluded_not_density_one
