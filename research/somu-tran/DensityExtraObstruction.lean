import DensityFiveSixths

namespace SomuTran.Density.Excluded
open SomuTran.Density

private def poly {p : ℕ} (a k : ZMod p) := a*k^2-(a-1)*k

private def omitted (p : ℕ) [NeZero p] (a : ZMod p) :=
  Finset.univ.filter fun r : ZMod p => ∀ k : ZMod p, poly a k ≠ r

private theorem five_omits_two : ∀ a : ZMod 5, a ≠ 0 → (omitted 5 a).card=2 := by decide +kernel
private theorem seven_omits_three : ∀ a : ZMod 7, a ≠ 0 → (omitted 7 a).card=3 := by decide +kernel
private theorem three_omits_two : ∀ a : ZMod 3, a ≠ 0 → ∀ k, poly a k ≠ 2 := by decide +kernel
private theorem eight_omits : ∀ t : ZMod 8,
    (∀ k, poly (2*t+1) k ≠ 4) ∨ (∀ k, poly (2*t+1) k ≠ 5) := by decide +kernel

private def encode (v x y : ℕ) := (105*v+560+336*x+120*y)%840

private lemma encoded {v x y : ℕ} (hv : v<8) (hx : x<5) (hy : y<7) :
    encode v x y%8=v ∧ encode v x y%3=2 ∧ encode v x y%5=x ∧ encode v x y%7=y := by
  unfold encode
  rw [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 840),Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 840),
    Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 840),Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 840)]
  omega

lemma small_practical {p : ℕ} (hpr : Nat.IsPractical p)
    (h3 : ¬3 ∣ p) (h5 : ¬5 ∣ p) (h7 : ¬7 ∣ p) (h8 : ¬8 ∣ p) : p ≤ 4 := by
  classical
  by_contra! h
  have h8p : 8 ≤ p := by
    by_contra! hl
    interval_cases p <;> norm_num at *
  obtain ⟨S,hS,hsum⟩ := hpr 8 h8p
  have hsub : S ⊆ ({1,2,4}:Finset ℕ) := by
    intro d hd
    have hle : d ≤ ∑ i ∈ S,i :=
      Finset.single_le_sum (f:=fun i : ℕ => i) (fun i _ => Nat.zero_le i) hd
    have hd0 := Nat.pos_of_mem_divisors (hS hd)
    have dvd := Nat.dvd_of_mem_divisors (hS hd)
    have h6 : ¬6 ∣ p := fun h => h3 ((by decide : 3 ∣ 6).trans h)
    have hn (m : ℕ) (hm : ¬m ∣ p) : d ≠ m := fun he => hm (he ▸ dvd)
    simp only [Finset.mem_insert,Finset.mem_singleton]
    have h3' := hn 3 h3
    have h5' := hn 5 h5
    have h6' := hn 6 h6
    have h7' := hn 7 h7
    have h8' := hn 8 h8
    omega
  have hh := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i : ℕ => i) hsub (by simp)
  norm_num at hh
  omega

private lemma poly_at (t k p : ℕ) :
    (Nat.polygonalNumber (4*t+4) k:ZMod p)=poly (2*(t:ZMod p)+1) k := by
  rw [← ordinary_eq_polygonalNumber (by omega : 4 ≤ 4*t+4)]
  have h := ordinary_even (s:=4*t+4) (a:=2*t+1) (b:=2*t) (by omega) (by omega) (by omega) k
  have hh := congrArg (fun v : ℤ => (v:ZMod p)) h
  push_cast at hh
  simpa [poly] using hh

private lemma avoids_divisor {q n r p : ℕ} (z : ZMod p) (he : n=q+r) (hn : n%p=z.val)
    (hbad : (r:ZMod p) ≠ z) [NeZero p] : ¬p ∣ q := by
  intro h
  apply hbad
  have hq : (q:ZMod p)=0 := (ZMod.natCast_eq_zero_iff ..).2 h
  calc
    _ = (n:ZMod p) := by rw [he,Nat.cast_add,hq,zero_add]
    _ = z := by rw [← ZMod.natCast_mod n p,hn];simp

private lemma extra_rows {s : ℕ} (hs : 4 ≤ s) (hb : s%12=0 ∨ s%12=4)
    (h5 : ¬5 ∣ s-2) (h7 : ¬7 ∣ s-2) :
    ∃ E : Finset ℕ, E.card=6 ∧ (∀ r∈E, r<840 ∧ Available r) ∧
      ∀ n, n%840∈E → ∀ p k : ℕ, Nat.IsPractical p → n=p+Nat.polygonalNumber s k → p ≤ 4 := by
  classical
  obtain ⟨t,rfl⟩ : ∃ t, s=4*t+4 := ⟨(s-4)/4,by omega⟩
  let a := 2*t+1
  have ha : 4*t+4-2=2*a := by dsimp [a];omega
  have hnz (p : ℕ) (h : ¬p ∣ 4*t+4-2) : (a:ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun hd => h (ha ▸ dvd_mul_of_dvd_right hd 2)
  have h3 : ¬3 ∣ 4*t+4-2 := by omega
  have hcast (p : ℕ) : (a:ZMod p)=2*(t:ZMod p)+1 := by simp [a]
  obtain ⟨v,hv,hn8⟩ : ∃ v : ℕ, (v=4 ∨ v=5) ∧ ∀ k : ZMod 8, poly (a:ZMod 8) k ≠ (v:ZMod 8) := by
    rcases eight_omits (t:ZMod 8) with h|h
    · exact ⟨4,Or.inl rfl,by simpa only [hcast,Nat.cast_ofNat] using h⟩
    · exact ⟨5,Or.inr rfl,by simpa only [hcast,Nat.cast_ofNat] using h⟩
  let F := (omitted 5 a).product (omitted 7 a)
  let f := fun w : ZMod 5 × ZMod 7 => encode v w.1.val w.2.val
  have data (w : ZMod 5 × ZMod 7) := encoded (v:=v) (by omega) w.1.val_lt w.2.val_lt
  have hi : Function.Injective f := by
    intro w z h
    apply Prod.ext <;> apply ZMod.val_injective
    · have h' := congrArg (·%5) h
      simpa only [f,(data w).2.2.1,(data z).2.2.1] using h'
    · have h' := congrArg (·%7) h
      simpa only [f,(data w).2.2.2,(data z).2.2.2] using h'
  refine ⟨F.image f,?_,?_,?_⟩
  · rw [Finset.card_image_of_injective _ hi]
    calc
      F.card = (omitted 5 a).card*(omitted 7 a).card := Finset.card_product _ _
      _ = 6 := by rw [five_omits_two _ (hnz 5 h5),seven_omits_three _ (hnz 7 h7)]
  · rintro r hr
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨h8,_,_,_⟩ := data w
    dsimp [f,encode] at *
    refine ⟨Nat.mod_lt _ (by decide),?_⟩
    unfold Available
    omega
  · intro n hn p k hp he
    obtain ⟨w,hw,hres⟩ := Finset.mem_image.mp hn
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hw
    have hx' := (Finset.mem_filter.mp hx).2 (k:ZMod 5)
    have hy' := (Finset.mem_filter.mp hy).2 (k:ZMod 7)
    have hmod (d : ℕ) (hd : d ∣ 840) : n%d=f w%d := by rw [←Nat.mod_mod_of_dvd n hd,hres]
    obtain ⟨d8,d3,d5,d7⟩ := data w
    apply small_practical hp
    · apply avoids_divisor (2:ZMod 3) he ((hmod 3 (by decide)).trans (by change f w%3=2;exact d3))
      rw [poly_at,←hcast]
      exact three_omits_two _ (hnz 3 h3) _
    · apply avoids_divisor w.1 he ((hmod 5 (by decide)).trans d5)
      rw [poly_at,←hcast]
      exact hx'
    · apply avoids_divisor w.2 he ((hmod 7 (by decide)).trans d7)
      rw [poly_at,←hcast]
      exact hy'
    · apply avoids_divisor (v:ZMod 8) he ((hmod 8 (by decide)).trans ?_)
      · rw [poly_at,←hcast]
        exact hn8 _
      · rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega : v<8)]
        exact d8

/-- The 140 previous rows modulo 840 together with six additional rows force
the positive practical summand to be at most 4. -/
theorem exceptional_count_extra {s : ℕ} (hs : 4 ≤ s) (hb : s%12=0 ∨ s%12=4)
    (h5 : ¬5 ∣ s-2) (h7 : ¬7 ∣ s-2) (X : ℕ) :
    146*(X/840) ≤ (exceptionsBelow s X).card+4*(X.sqrt+1) := by
  classical
  obtain ⟨E,hE,hinside,hsmall⟩ := extra_rows hs hb h5 h7
  let O := (Finset.range 840).filter fun r => r%12=2 ∨ r%12=11
  let R := O ∪ E
  have hO : O.card=140 := by dsimp [O];decide +kernel
  have hdis : Disjoint O E := by
    apply Finset.disjoint_left.2
    intro r ho he
    have h := (hinside r he).2
    rcases (Finset.mem_filter.1 ho).2 with h'|h'
    · exact h.1 h'
    · exact h.2 h'
  have hR : R.card=146 := by rw [show R=O ∪ E by rfl,Finset.card_union_of_disjoint hdis,hO,hE]
  have hlt {r : ℕ} (hr : r∈R) : r<840 := by
    rcases Finset.mem_union.1 hr with ho|he
    · exact Finset.mem_range.1 (Finset.mem_filter.1 ho).1
    · exact (hinside r he).1
  let A := (Finset.range (X/840)).product R
  let f := fun z : ℕ × ℕ => 840*z.1+z.2
  let F := (Finset.range (X.sqrt+1)).product (Finset.Icc 1 4)
  let g := fun z : ℕ × ℕ => z.2+Nat.polygonalNumber s z.1
  have hf : Set.InjOn f A := by
    rintro ⟨i,a⟩ hi ⟨j,b⟩ hj he
    have ha := hlt (Finset.mem_product.1 hi).2
    have hb := hlt (Finset.mem_product.1 hj).2
    dsimp [f] at he
    exact Prod.ext (by omega) (by omega)
  have hsub : A.image f ⊆ exceptionsBelow s X ∪ F.image g := by
    intro n hn
    obtain ⟨⟨i,r⟩,hA,he⟩ := Finset.mem_image.1 hn
    obtain ⟨hi,hr⟩ := Finset.mem_product.1 hA
    have hix : i<X/840 := Finset.mem_range.1 hi
    have hrr := hlt hr
    change 840*i+r=n at he
    have hnX : n<X := by omega
    have hmod : n%840=r := by omega
    apply Finset.mem_union.2
    by_cases hx : Represented s n
    · obtain ⟨p,k,hp,hpr,hpk⟩ := hx
      have hp4 : p ≤ 4 := by
        rcases Finset.mem_union.1 hr with ho|hE
        · have h12 := (Finset.mem_filter.1 ho).2
          have hn12 : n%12=2 ∨ n%12=11 := by omega
          have := only_small_practicals hs hb hn12 hp hpr hpk
          omega
        · exact hsmall n (hmod ▸ hE) p k hpr hpk
      have hk : k ≤ X.sqrt := Nat.le_sqrt'.2 ((square_le_polygonal hs k).trans (by omega))
      exact Or.inr (Finset.mem_image.2 ⟨(k,p),Finset.mem_product.2
        ⟨Finset.mem_range.2 (by omega),Finset.mem_Icc.2 ⟨hp,hp4⟩⟩,hpk.symm⟩)
    · exact Or.inl (Finset.mem_filter.2 ⟨Finset.mem_range.2 hnX,hx⟩)
  have hA : (A.image f).card=146*(X/840) := by
    rw [Finset.card_image_of_injOn hf]
    exact (Finset.card_product _ _).trans (by rw [Finset.card_range,hR,mul_comm])
  have hF : (F.image g).card ≤ 4*(X.sqrt+1) := by
    apply Finset.card_image_le.trans
    exact (Finset.card_product _ _).le.trans (by simp [mul_comm])
  rw [←hA]
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le ..).trans (Nat.add_le_add_left hF _))

open Filter Topology in
/-- In every remaining excluded family, the lower density of exceptions is at least 73/420. -/
theorem exceptional_lower_density_extra {s : ℕ} (hs : 4 ≤ s) (hb : s%12=0 ∨ s%12=4)
    (h5 : ¬5 ∣ s-2) (h7 : ¬7 ∣ s-2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, 73/420-ε ≤ ((exceptionsBelow s X).card:ℝ)/X := by
  obtain ⟨K,hK⟩ := exists_nat_gt (130000/ε)
  filter_upwards [eventually_ge_atTop ((K+1)^2)] with X hX
  have hu : K+1 ≤ X.sqrt := Nat.le_sqrt'.2 hX
  have hx : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by nlinarith)
  have hu1 : 1 ≤ (X.sqrt:ℝ) := by exact_mod_cast (show 1 ≤ X.sqrt by omega)
  have hKu : (K:ℝ) ≤ X.sqrt := by exact_mod_cast (show K ≤ X.sqrt by omega)
  have hscale : (130000:ℝ) ≤ ε*(X.sqrt:ℝ) := by
    have hh := (div_le_iff₀ hε).1 hK.le
    linarith [mul_le_mul_of_nonneg_left hKu hε.le]
  have hsq : (X.sqrt:ℝ)*(X.sqrt:ℝ) ≤ X := by exact_mod_cast Nat.sqrt_le X
  have herror : 3360*(X.sqrt:ℝ)+125854 ≤ ε*(X:ℝ) := by
    have hu2 : 0 ≤ (X.sqrt:ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hscale hu2,mul_le_mul_of_nonneg_left hsq hε.le]
  have hfin := exceptional_count_extra hs hb h5 h7 X
  have hnat : 146*X ≤ 840*(exceptionsBelow s X).card+3360*X.sqrt+125854 := by omega
  have hre : (146:ℝ)*X ≤ 840*((exceptionsBelow s X).card:ℝ)+3360*(X.sqrt:ℝ)+125854 := by exact_mod_cast hnat
  apply (le_div_iff₀ hx).2
  nlinarith [mul_nonneg hε.le hx.le]

open Filter Topology in
theorem multiplicity_density_five_sixths_iff {s K : ℕ} (hs : 4 ≤ s) (hK : 1 ≤ K) :
    Tendsto (fun X : ℕ => (propCount (ManyRepresentations s K) X:ℝ)/X) atTop (𝓝 (5/6:ℝ)) ↔
      (s%12=0 ∨ s%12=4) ∧ (5 ∣ s-2 ∨ 7 ∣ s-2) := by
  classical
  refine ⟨?_,fun h => multiplicity_density_five_sixths hs h.1 h.2 hK⟩
  intro H
  have hb : s%12=0 ∨ s%12=4 := by
    by_contra! h
    have he := tendsto_nhds_unique H (multiplicity_density_one hs h.1 h.2 K)
    norm_num at he
  refine ⟨hb,?_⟩
  by_contra! h
  have hexc := exceptional_lower_density_extra hs hb h.1 h.2 (show (0:ℝ)<1/420 by norm_num)
  have hpr := H.eventually (lt_mem_nhds (show (349/420:ℝ)<5/6 by norm_num))
  obtain ⟨X,hX,hE,hR⟩ := ((eventually_ge_atTop (1:ℕ)).and (hexc.and hpr)).exists
  have hx : 0 < (X:ℝ) := by exact_mod_cast hX
  have hle : propCount (ManyRepresentations s K) X ≤ (representedBelow s X).card := by
    rw [propCount_eq]
    apply Finset.card_le_card
    intro n hn
    obtain ⟨hr,⟨S,hS,hw⟩⟩ := Finset.mem_filter.1 hn
    obtain ⟨k,hk⟩ := Finset.card_pos.1 (hK.trans hS)
    obtain ⟨p,hp,hp',hpk⟩ := hw k hk
    exact Finset.mem_filter.2 ⟨hr,⟨p,k,hp,hp',hpk⟩⟩
  have hcount : (representedBelow s X).card+(exceptionsBelow s X).card=X := by
    unfold representedBelow exceptionsBelow
    simpa using Finset.card_filter_add_card_filter_not (s:=Finset.range X) (p:=Represented s)
  have htotal : (propCount (ManyRepresentations s K) X:ℝ)/X+((exceptionsBelow s X).card:ℝ)/X ≤ 1 := by
    rw [←add_div,div_le_one hx]
    exact_mod_cast ((Nat.add_le_add_right hle _).trans_eq hcount)
  change (349/420:ℝ)<(propCount (ManyRepresentations s K) X:ℝ)/X at hR
  linarith

end SomuTran.Density.Excluded

#print axioms SomuTran.Density.Excluded.exceptional_count_extra
#print axioms SomuTran.Density.Excluded.multiplicity_density_five_sixths_iff
