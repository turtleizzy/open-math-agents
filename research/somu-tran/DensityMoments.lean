import DensityClassification

namespace SomuTran.Density

/-- Exact CRT factorization for arbitrary real local weights at distinct primes. -/
theorem crt_product_sum (P : Finset ℕ) (hP : ∀ p∈P, p.Prime)
    (f : (p : ℕ) → ZMod p → ℝ) :
    (∑ n∈Finset.range (∏ p∈P,p), ∏ p∈P,f p (n:ZMod p)) =
      ∏ p : P, (by
        letI : NeZero p.val := ⟨(hP p p.property).ne_zero⟩
        exact ∑ x : ZMod p.val, f p.val x) := by
  classical
  let a (p : P) : ℕ := p.val
  let W := ∏ p : P,a p
  have hw : W=∏ p∈P,p := Finset.prod_attach P id
  have hwpos : 0 < W := Finset.prod_pos fun p _ => (hP p.val p.property).pos
  let : NeZero W := ⟨hwpos.ne'⟩
  let (p : P) : NeZero (a p) := ⟨(hP p.val p.property).ne_zero⟩
  have cop : Pairwise (Function.onFun Nat.Coprime a) := by
    intro p q h
    exact (Nat.coprime_primes (hP p p.property) (hP q q.property)).mpr (fun he => h (Subtype.ext he))
  let E := ZMod.prodEquivPi a cop
  let eW : Fin W ≃ ZMod W :=
    { toFun := fun n => (n.val : ZMod W)
      invFun := fun x => ⟨x.val,x.val_lt⟩
      left_inv := fun n => Fin.ext (by simp [ZMod.val_natCast,Nat.mod_eq_of_lt n.isLt])
      right_inv := fun x => ZMod.natCast_zmod_val x }
  have reduce (n : Fin W) (p : P) :
      E (eW n) p = (n.val:ZMod (a p)) := by
    change ZMod.prodEquivPi a cop ((n.val:ℕ):ZMod W) p = _
    rw [ZMod.prodEquivPi_apply]
    exact map_natCast _ _
  have hsum : (∑ n∈Finset.range W, (∏ p∈P, f p (n:ZMod p))) =
      ∏ p:P, ∑ x:ZMod (a p),f (a p) x := by
    rw [← Fin.sum_univ_eq_sum_range, Fintype.prod_sum]
    let e := eW.trans E.toEquiv
    rw [← e.sum_comp (fun x => ∏ p:P,f (a p) (x p))]
    apply Finset.sum_congr rfl
    intro n _
    rw [← Finset.prod_attach P (fun p => f p (n.val:ZMod p))]
    apply Finset.prod_congr rfl
    intro p _
    change _=f (a p) (E (eW n) p)
    rw [reduce]
  rw [← hw]
  exact hsum

/-- For j≤p, j independent powers of the reciprocal local inflation lower
the good weight by at least j/(2p). -/
private lemma reciprocal_pow {p j : ℕ} (hp : 0 < p) (hj : j ≤ p) :
    ((p:ℝ)/(p+1))^j ≤ 1-(j:ℝ)/(2*p) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hj' : (j:ℝ) ≤ p := by exact_mod_cast hj
  let t : ℝ := j/p
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := (div_le_one hp').mpr hj'
  have hb := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/p by linarith [show (0:ℝ) ≤ 1/p by positivity]) j
  have hden : (1+(1:ℝ)/p)^j > 0 := by positivity
  have hr : (p:ℝ)/(p+1)=(1+1/(p:ℝ))⁻¹ := by field_simp
  have hi : ((1+1/(p:ℝ))^j)⁻¹ ≤ (1+t)⁻¹ := by
    apply inv_anti₀ (by linarith)
    simpa [t,div_eq_mul_inv] using hb
  have hmul := mul_nonneg ht0 (sub_nonneg.mpr ht1)
  have hu : (1+t)⁻¹ ≤ 1-t/2 := by
    rw [inv_eq_one_div,div_le_iff₀ (by linarith)]
    nlinarith
  rw [hr,inv_pow]
  calc
    _ ≤ 1-t/2 := hi.trans hu
    _ = _ := by dsimp [t]; ring

/-- Mean of a local weight equal to 1 off the split residues and a value
at most 1−d on them. -/
private lemma split_mean {s p : ℕ} (h : p.Prime ∧ 5≤p ∧ ¬p ∣ s-2) {t d : ℝ}
    (hd : 0≤d) (ht : t ≤ 1-d) :
    letI : NeZero p := ⟨h.1.ne_zero⟩
    (∑ x : ZMod p, if splitAt s p x then t else 1) ≤ (p:ℝ)*Real.exp (-d/3) := by
  classical
  let : NeZero p := ⟨h.1.ne_zero⟩
  let G := Finset.univ.filter (splitAt s p)
  have hc : (p:ℝ) ≤ 3*(G.card:ℝ) := by exact_mod_cast local_split_card h.1 h.2.1 h.2.2
  have he (x : ZMod p) : (if splitAt s p x then t else 1) =
      1-(if splitAt s p x then (1-t) else 0) := by split_ifs <;> ring
  have hsum : (∑ x : ZMod p, if splitAt s p x then t else 1) = (p:ℝ)-G.card*(1-t) := by
    simp only [he,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,mul_one]
    rw [← Finset.sum_filter]
    simp [G]
    ring
  have h1 := mul_le_mul_of_nonneg_right hc hd
  have h2 := mul_le_mul_of_nonneg_left (by linarith : d ≤ 1-t) (by positivity : (0:ℝ) ≤ G.card)
  have hb := mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg (d/3)) (by positivity : (0:ℝ) ≤ p)
  rw [neg_div]
  rw [hsum]
  linarith

theorem local_power_mean {s p j : ℕ} (hp : p.Prime ∧ 5≤p ∧ ¬p ∣ s-2) (hj : j ≤ p) :
    letI : NeZero p := ⟨hp.1.ne_zero⟩
    (∑ x : ZMod p, (localWeight s p x)^j) ≤ (p:ℝ)*Real.exp (-(j:ℝ)/(6*p)) := by
  classical
  let : NeZero p := ⟨hp.1.ne_zero⟩
  have he (x : ZMod p) : (localWeight s p x)^j =
      if splitAt s p x then ((p:ℝ)/(p+1))^j else 1 := by
    unfold localWeight
    split_ifs <;> simp
  simp_rw [he]
  have ht := split_mean hp (d:=(j:ℝ)/(2*p)) (by positivity) (reciprocal_pow hp.1.pos hj)
  convert ht using 3
  ring


private theorem crt_product_bound (P : Finset ℕ) (hP : ∀ p∈P, p.Prime)
    (f : (p : ℕ) → ZMod p → ℝ) (g : ℕ → ℝ)
    (hnon : ∀ p∈P, ∀ x : ZMod p, 0 ≤ f p x)
    (hlocal : ∀ p (hp : p∈P), letI : NeZero p := ⟨(hP p hp).ne_zero⟩
      (∑ x : ZMod p,f p x) ≤ (p:ℝ)*Real.exp (-(g p))) :
    (∑ n∈Finset.range (∏ p∈P,p), ∏ p∈P,f p (n:ZMod p)) ≤
      ((∏ p∈P,p:ℕ):ℝ)*Real.exp (-(∑ p∈P,g p)) := by
  classical
  rw [crt_product_sum P hP]
  calc
    _ ≤ ∏ p:P,(p.val:ℝ)*Real.exp (-(g p.val)) := by
      apply Finset.prod_le_prod
      · intro p _; exact Finset.sum_nonneg (fun x _ => hnon p p.property x)
      · intro p _; exact hlocal p p.property
    _ = _ := by
      rw [Finset.prod_mul_distrib,← Real.exp_sum,Finset.sum_neg_distrib,
        ← Finset.sum_attach P g]
      congr 1
      push_cast
      exact Finset.prod_attach P (fun p => (p:ℝ))

/-- The jth moment of inverse abundance over a whole period. -/
theorem period_power_mean {s j : ℕ} (P : Finset ℕ)
    (hP : ∀ p∈P, p.Prime ∧ 5 ≤ p ∧ ¬p ∣ s-2) (hjp : ∀ p∈P,j ≤ p) :
    (∑ n∈Finset.range (∏ p∈P,p),(periodWeight s P n)^j) ≤
      ((∏ p∈P,p:ℕ):ℝ)*Real.exp (-((j:ℝ)/6*(∑ p∈P,1/(p:ℝ)))) := by
  classical
  have hb := crt_product_bound P (fun p hp => (hP p hp).1)
    (fun p x => (localWeight s p x)^j) (fun p => (j:ℝ)/(6*p))
    (fun p hp x => pow_nonneg (localWeight_pos _ _ (hP p hp).1.pos x).le _)
    (fun p hp => by simpa [neg_div] using local_power_mean (hP p hp) (hjp p hp))
  have hs : (∑ p∈P,(j:ℝ)/(6*p))=(j:ℝ)/6*(∑ p∈P,1/(p:ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro _ _; ring
  simpa only [periodWeight,Finset.prod_pow,hs] using hb

/-- A distinct good prime halves this auxiliary weight. -/
noncomputable def countWeight (s p : ℕ) (x : ZMod p) : ℝ :=
  if splitAt s p x then 1/2 else 1

/-- Exponential moment controlling the number of good primes. -/
theorem count_mean {s : ℕ} (P : Finset ℕ)
    (hP : ∀ p∈P,p.Prime ∧ 5 ≤ p ∧ ¬p ∣ s-2) :
    (∑ n∈Finset.range (∏ p∈P,p),(1/2:ℝ)^(goodSubset s n P).card) ≤
      ((∏ p∈P,p:ℕ):ℝ)*Real.exp (-(P.card:ℝ)/6) := by
  classical
  have hlocal (p) (hp : p∈P) :
      letI : NeZero p := ⟨(hP p hp).1.ne_zero⟩
      (∑ x : ZMod p,countWeight s p x) ≤ (p:ℝ)*Real.exp (-(1/6)) := by
    let : NeZero p := ⟨(hP p hp).1.ne_zero⟩
    convert split_mean (hP p hp) (t:=1/2) (d:=1/2) (by norm_num) (by norm_num) using 3 <;> norm_num [countWeight]
  have he (n : ℕ) : (1/2:ℝ)^(goodSubset s n P).card =
      ∏ p∈P,countWeight s p (n:ZMod p) := by
    rw [← Finset.prod_const]
    unfold goodSubset
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro p hp
    have h := hP p hp
    have hx : Good s n p ↔ splitAt s p (n:ZMod p) :=
      ⟨fun H => H.2.2.2,fun H => ⟨h.1,h.2.1,h.2.2,H⟩⟩
    rw [hx,countWeight]
  have hn (p) (_ : p∈P) (x : ZMod p) : 0 ≤ countWeight s p x := by
    unfold countWeight; split_ifs <;> norm_num
  have hb := crt_product_bound P (fun p hp => (hP p hp).1) (countWeight s)
    (fun _ => 1/6) hn hlocal
  simp_rw [he]
  apply hb.trans_eq
  congr 2
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

end SomuTran.Density
