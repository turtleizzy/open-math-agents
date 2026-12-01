import EnergyTriples
import EnergyWheel
import ShiftedPrimeTheorem

/-! A fixed squarefree wheel and the prime number theorem in its reduced
residue classes bound the additive energy of the primes. -/
namespace A399669.Energy
open Finset Filter Topology

private noncomputable def allowed (d : ℕ) [NeZero d] :=
  Finset.univ.filter fun t : Triple (ZMod d) => IsUnit (form t)

private def primeCell (d N : ℕ) (a : ZMod d) :=
  (Nat.primesLE N).filter fun n => n ≡ a.val [MOD d]

private def cells (d N : ℕ) (t : Triple (ZMod d)) :=
  primeCell d N t.1 ×ˢ (primeCell d N t.2.1 ×ˢ primeCell d N t.2.2)

private lemma prime_isUnit {d p : ℕ} (hd : 0<d) (h : d<p) (hp : p.Prime) :
    IsUnit (p:ZMod d) := by
  apply (ZMod.isUnit_iff_coprime p d).2
  exact hp.coprime_iff_not_dvd.2 (fun hdiv => h.not_ge (Nat.le_of_dvd hd hdiv))

private lemma cell_mem {d p N : ℕ} (hp : p.Prime) (h : p<N) :
    p∈primeCell d N (p:ZMod d) := by
  exact mem_filter.2 ⟨Nat.mem_primesLE.2 ⟨h.le,hp⟩,by simp [Nat.ModEq,ZMod.val_natCast]⟩

private theorem wheel_bound (d N : ℕ) [NeZero d] :
    (primeTriples N).card ≤ (∑ t∈allowed d,(cells d N t).card)+4*(d+1)*N^2 := by
  classical
  have hd := Nat.pos_of_ne_zero (NeZero.ne d)
  let K := (allowed d).biUnion (cells d N)
  let I := range N
  let J := range (d+1)
  let A := J ×ˢ (I ×ˢ I)
  let B := I ×ˢ (J ×ˢ I)
  let C := I ×ˢ (I ×ˢ J)
  let D := (primeTriples N).filter fun t => t.1+t.2.1-t.2.2≤d
  have hs : primeTriples N ⊆ (((K∪A)∪B)∪C)∪D := by
    rintro ⟨x,y,z⟩ h
    obtain ⟨hbox,hx,hy,hz,hxyz,hq⟩ := mem_filter.1 h
    obtain ⟨xN,yN,zN⟩ := mem_box.1 hbox
    change x<N at xN
    change y<N at yN
    change z<N at zN
    simp only [mem_union]
    by_cases ha : x≤d
    · exact Or.inl (Or.inl (Or.inl (Or.inr (mem_product.2 ⟨mem_range.2 (by omega),
        mem_product.2 ⟨mem_range.2 yN,mem_range.2 zN⟩⟩))))
    by_cases hb : y≤d
    · exact Or.inl (Or.inl (Or.inr (mem_product.2 ⟨mem_range.2 xN,mem_product.2
        ⟨mem_range.2 (Nat.lt_succ_of_le hb),mem_range.2 zN⟩⟩)))
    by_cases hc : z≤d
    · exact Or.inl (Or.inr (mem_product.2 ⟨mem_range.2 xN,mem_product.2 ⟨mem_range.2 yN,
        mem_range.2 (Nat.lt_succ_of_le hc)⟩⟩))
    by_cases ha4 : x+y-z≤d
    · exact Or.inr (mem_filter.2 ⟨h,ha4⟩)
    have h4 := prime_isUnit hd (lt_of_not_ge ha4) hq
    rw [Nat.cast_sub hxyz,Nat.cast_add] at h4
    have hu := ((((prime_isUnit hd (lt_of_not_ge ha) hx).mul
      (prime_isUnit hd (lt_of_not_ge hb) hy)).mul (prime_isUnit hd (lt_of_not_ge hc) hz)).mul h4)
    apply Or.inl (Or.inl (Or.inl (Or.inl ?_)))
    refine mem_biUnion.2 ⟨((x:ZMod d),(y:ZMod d),(z:ZMod d)),mem_filter.2 ⟨mem_univ _,hu⟩,?_⟩
    exact mem_product.2 ⟨cell_mem hx xN,mem_product.2 ⟨cell_mem hy yN,cell_mem hz zN⟩⟩
  have hb : D.card ≤ A.card := by
    apply Finset.card_le_card_of_injOn (fun t => (t.1+t.2.1-t.2.2,t.1,t.2.1))
    · intro t ht
      obtain ⟨hpp,hsmall⟩ := mem_filter.1 ht
      obtain ⟨hx,hy,hz⟩ := mem_box.1 (mem_filter.1 hpp).1
      exact mem_product.2 ⟨mem_range.2 (Nat.lt_succ_of_le hsmall),mem_product.2 ⟨mem_range.2 hx,mem_range.2 hy⟩⟩
    · rintro ⟨x,y,z⟩ ht ⟨x',y',z'⟩ ht' he
      change (x+y-z,x,y)=(x'+y'-z',x',y') at he
      simp only [Prod.mk.injEq] at he
      obtain ⟨h1,rfl,rfl⟩ := he
      have hh := (mem_filter.1 (mem_filter.1 ht).1).2.2.2.2.1
      have hh' := (mem_filter.1 (mem_filter.1 ht').1).2.2.2.2.1
      change z≤x+y at hh
      change z'≤x+y at hh'
      have : z=z' := by omega
      subst z'
      rfl
  have h0 := Finset.card_le_card hs
  have h1 := card_union_le (((K∪A)∪B)∪C) D
  have h2 := card_union_le ((K∪A)∪B) C
  have h3 := card_union_le (K∪A) B
  have h4 := card_union_le K A
  have ha : A.card=(d+1)*N^2 := by simp [A,I,J,pow_two]
  have he : B.card=A.card := by simp [B,A,I,J];ring
  have hf : C.card=A.card := by simp [C,A,I,J];ring
  have hsum : K.card ≤ ∑ t∈allowed d,(cells d N t).card := card_biUnion_le
  have : (primeTriples N).card ≤ (∑ t∈allowed d,(cells d N t).card)+4*A.card := by omega
  simpa only [ha,Nat.mul_assoc] using this

private lemma wheel_limit (d : ℕ) [NeZero d] :
    Tendsto (fun N : ℕ => (∑ t∈allowed d,((cells d N t).card:ℝ))*(Real.log N/N)^3)
      atTop (𝓝 (cellDensity d)) := by
  have hd := Nat.pos_of_ne_zero (NeZero.ne d)
  have h (a : ZMod d) (ha : IsUnit a) :
      Tendsto (fun N : ℕ => ((primeCell d N a).card:ℝ)*(Real.log N/N)) atTop
        (𝓝 (d.totient:ℝ)⁻¹) := by
    have hcop : a.val.Coprime d := (ZMod.isUnit_iff_coprime a.val d).1 (by simpa using ha)
    simpa only [primeCell,mul_div_assoc] using A399669.primeClassAsymptotic d a.val hd hcop
  have hs (t : Triple (ZMod d)) (ht : t∈allowed d) :
      Tendsto (fun N : ℕ => ((cells d N t).card:ℝ)*(Real.log N/N)^3) atTop
        (𝓝 ((d.totient:ℝ)⁻¹^3)) := by
    obtain ⟨⟨⟨ha,hb⟩,hc⟩,he⟩ := (show ((IsUnit t.1 ∧ IsUnit t.2.1) ∧ IsUnit t.2.2) ∧
      IsUnit (t.1+t.2.1-t.2.2) by simpa only [form,IsUnit.mul_iff] using (mem_filter.1 ht).2)
    convert ((h _ ha).mul (h _ hb)).mul (h _ hc) using 1
    · funext N
      simp only [cells,card_product,Nat.cast_mul]
      ring
    · ring
  have W := tendsto_finsetSum (allowed d) hs
  simpa only [←sum_mul,sum_const,nsmul_eq_mul,←cellCount_eq_card_filter,allowed,
    cellDensity,inv_pow,div_eq_mul_inv] using W

private lemma boundary_limit (d : ℕ) :
    Tendsto (fun N : ℕ => (4*(d+1):ℝ)*(N:ℝ)^2*(Real.log N/N)^3) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop 3 (show 0<(1:ℝ) by norm_num)).tendsto_div_nhds_zero
  have H := (h.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (4*(d+1:ℝ))
  rw [mul_zero] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
  have hn : (N:ℝ)≠0 := by exact_mod_cast (show N≠0 by omega)
  change _*(Real.log (N:ℝ)^(3:ℝ)/(N:ℝ)^(1:ℝ)) = _
  norm_num [Real.rpow_natCast]
  field_simp

/-- The number of ordered prime triples with positive prime fourth form is
little-o of the cube of the prime-number-theorem scale. -/
theorem primeTriples_density_zero :
    Tendsto (fun N : ℕ => ((primeTriples N).card:ℝ)*(Real.log N/N)^3) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨P,_,hpos,_,hd⟩ := exists_small_cell_density 2 hε
  let d := ∏ p∈P,p
  let : NeZero d := ⟨hpos.ne'⟩
  have h := ((wheel_limit d).add (boundary_limit d))
  rw [add_zero] at h
  filter_upwards [h.eventually_lt_const hd,eventually_ge_atTop (1:ℕ)] with N hN h1
  have hlog : 0≤Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast h1)
  have h' : ((primeTriples N).card:ℝ) ≤ (∑ t∈allowed d,((cells d N t).card:ℝ))+
      4*(d+1:ℝ)*(N:ℝ)^2 := by exact_mod_cast wheel_bound d N
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_right h' (by positivity)).trans_lt (by simpa only [add_mul] using hN)

end A399669.Energy
#print axioms A399669.Energy.primeTriples_density_zero
