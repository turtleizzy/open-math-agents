import Dec30CBReflectHeights
import Dec30CBReflectExclude
import Dec29ICNSectionMass

/-! Density zero for all integral reciprocal slopes and all cube multiples. -/

noncomputable section
namespace ThreeCubesResearch.Bridge.Reflect

open NX.Toric
open scoped Classical

set_option maxHeartbeats 2500000

section Sieve

open Filter Topology Finset ICN.Section

variable {q : ℕ} [NeZero q] {a : ZMod q}

theorem large (u : IsUnit a) (b : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ (p:ZMod q)=a) ∧ b<∑ p ∈ S, (1:ℝ)/p := by
  by_contra! h
  apply harmonic_diverges a u
  refine summable_of_sum_le (c:=b) ?_ ?_
  · intro p
    unfold ICN.Section.harmonic
    split <;> positivity
  intro S
  unfold ICN.Section.harmonic
  rw [←sum_filter]
  exact h _ (fun _ i => (mem_filter.mp i).2)

theorem ratio {S : Finset ℕ} (h : ∀ p ∈ S, p.Prime) :
    ((∏ p ∈ S, p).totient:ℝ)=
      (∏ p ∈ S, (p:ℝ)) * (∏ p ∈ S, (1-(1:ℝ)/p)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S i ih =>
    have j := h p (mem_insert_self _ _)
    have t (r) (z : r ∈ S) := h r (mem_insert_of_mem z)
    have v : p.Coprime (∏ r ∈ S, r) := Nat.coprime_prod_right_iff.mpr
      (fun r z => (Nat.coprime_primes j (t r z)).mpr (by rintro rfl;exact i z))
    have x : (p:ℝ)≠0 := by exact_mod_cast j.ne_zero
    rw [prod_insert i,prod_insert i,prod_insert i,Nat.totient_mul v,
      Nat.cast_mul,Nat.totient_prime j,Nat.cast_sub j.one_le,Nat.cast_one,ih t]
    field_simp

theorem modulus (u : IsUnit a) (ε : ℝ) (v : 0<ε) :
    ∃ M : ℕ, 0<M ∧ (M.totient:ℝ)≤ ε*M ∧
      ∀ n : ℕ, (∀ p : ℕ, p.Prime → (p:ZMod q)=a → ¬p∣n) → M.Coprime n := by
  obtain ⟨S,h,l⟩ := large u (-Real.log ε)
  refine ⟨∏ p ∈ S, p,prod_pos (fun p i => (h p i).1.pos),?_,?_⟩
  · have e (p : ℕ) (i : p ∈ S) : 1-(1:ℝ)/p ≤ Real.exp (-(1/(p:ℝ))) :=
      le_trans (by linarith) (Real.add_one_le_exp _)
    have W (p : ℕ) (i : p ∈ S) : 0≤ 1-(1:ℝ)/p := by
      exact sub_nonneg.mpr (div_le_self (by positivity) (by exact_mod_cast (h p i).1.one_le))
    rw [ratio (fun p i => (h p i).1),Nat.cast_prod,mul_comm ε]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans (prod_le_prod W e)
    rw [←Real.exp_sum,sum_neg_distrib,←Real.le_log_iff_exp_le v]
    linarith only [l]
  intro n z
  exact Nat.coprime_prod_left_iff.mpr fun p i =>
    (h p i).1.coprime_iff_not_dvd.mpr (z p (h p i).1 (h p i).2)

theorem count {P : ℕ→Prop} {M : ℕ} (u : 0<M) (v : ∀ n, P n → M.Coprime n) (N : ℕ) :
    (bin P N).card≤ M.totient*(N/M+1) := by
  let T := ((range M).filter M.Coprime) ×ˢ (range (N/M+1))
  have e : T.card=M.totient*(N/M+1) := by unfold T;rw [card_product,card_range];rfl
  rw [←e]
  refine card_le_card_of_injOn (fun n => (n%M,n/M)) ?_ ?_
  · intro n i
    obtain ⟨j,k⟩ := mem_filter.mp i
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt n u),by
      rw [←Nat.coprime_add_mul_left_right M (n%M) (n/M),Nat.mod_add_div]
      exact v n k⟩,mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp j).2))⟩
  intro n _ m _ f
  have g := congrArg (fun z : ℕ×ℕ => z.1+M*z.2) f
  simpa only [Nat.mod_add_div] using g

theorem avoid {P : ℕ→Prop} (u : IsUnit a)
    (v : ∀ n, P n → ∀ p : ℕ, p.Prime → (p:ZMod q)=a → ¬p∣n) :
    Tendsto (freq P) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε h
  obtain ⟨M,i,b,t⟩ := modulus u (ε/3) (by positivity)
  filter_upwards [eventually_ge_atTop M] with N j
  have l : (0:ℝ)< N := by exact_mod_cast i.trans_le j
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (freq_nonneg _ _),freq,div_lt_iff₀ l]
  have A : ((bin P N).card:ℝ)≤ (M.totient:ℝ)*((N/M+1:ℕ):ℝ) := by
    exact_mod_cast count i (fun n s => t n (v n s)) N
  have c : (M:ℝ)*((N/M+1:ℕ):ℝ)≤ 2*(N:ℝ) := by
    exact_mod_cast (show M*(N/M+1)≤ 2*N by
      have := Nat.mul_div_le N M
      rw [mul_add,mul_one]
      omega)
  apply lt_of_le_of_lt (A.trans (mul_le_mul_of_nonneg_right b (by positivity)))
  rw [mul_assoc]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left c (by positivity))
  nlinarith [mul_pos h l]

#print axioms avoid

end Sieve

section Density

open Filter Topology Finset

theorem freq_mono {P Q : ℕ→Prop} (i : ∀ n, P n → Q n) (N : ℕ) : freq P N ≤ freq Q N := by
  unfold freq
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (by positivity)
  intro n j
  exact mem_filter.mpr ⟨(mem_filter.mp j).1,i _ (mem_filter.mp j).2⟩

theorem covers {ι : Type} [Nonempty ι] {P : ℕ→Prop} {Q : ι→ℕ→Prop}
    {c : ι→ℝ} (s : Summable c) (b : ∀ i N, freq (Q i) N ≤ c i)
    (l : ∀ i, Tendsto (freq (Q i)) atTop (𝓝 0)) (u : ∀ n, P n → ∃ i, Q i n) :
    Tendsto (freq P) atTop (𝓝 0) := by
  have H : Tendsto (fun N => ∑' i, freq (Q i) N) atTop (𝓝 0) := by
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
      (f:=fun N i => freq (Q i) N) (g:=fun _ => 0) s l
      (Eventually.of_forall fun N i => by rw [Real.norm_of_nonneg (freq_nonneg _ _)]; exact b i N)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H (freq_nonneg P) ?_
  intro N
  have S : Summable (fun i => freq (Q i) N) :=
    Summable.of_nonneg_of_le (fun i => freq_nonneg _ _) (fun i => b i N) s
  choose! f t using u
  let T := (bin P N).image f
  have A : bin P N ⊆ T.biUnion (fun i => bin (Q i) N) := by
    intro n j
    exact mem_biUnion.mpr ⟨f n,mem_image_of_mem _ j,
      mem_filter.mpr ⟨(mem_filter.mp j).1,t n (mem_filter.mp j).2⟩⟩
  apply le_trans _ (S.sum_le_tsum T (fun i _ => freq_nonneg _ _))
  unfold freq
  rw [←sum_div,←Nat.cast_sum]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr ((card_le_card A).trans card_biUnion_le)) (by positivity)

theorem join_zero {P Q R : ℕ→Prop} (p : Tendsto (freq P) atTop (𝓝 0))
    (q : Tendsto (freq Q) atTop (𝓝 0)) (v : ∀ n, R n → P n ∨ Q n) :
    Tendsto (freq R) atTop (𝓝 0) := by
  have f := p.add q
  rw [zero_add] at f
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds f (freq_nonneg R) ?_
  intro N
  have h : bin R N ⊆ bin P N ∪ bin Q N := by
    intro n j
    obtain ⟨a,b⟩ := mem_filter.mp j
    exact mem_union.mpr ((v _ b).imp (fun m => mem_filter.mpr ⟨a,m⟩)
      (fun m => mem_filter.mpr ⟨a,m⟩))
  dsimp only [Pi.add_apply,freq]
  rw [←add_div,←Nat.cast_add]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr ((card_le_card h).trans (card_union_le _ _))) (by positivity)

def Sloped (k : ℤ) (n : ℕ) := k≠0 ∧ ∃ a b c, Entry (n:ℤ) k a b c

theorem sloped_zero (k : ℤ) : Tendsto (freq (Sloped k)) atTop (𝓝 0) := by
  by_cases t : k=0
  · have f : freq (Sloped k)=(fun _ => 0) := by ext N;simp [freq,bin,Sloped,t]
    rw [f]
    exact tendsto_const_nhds
  obtain ⟨q,j,a,v,w⟩ := excluded t
  refine avoid v ?_
  rintro n ⟨-,A,B,C,f⟩ p h e
  exact w p h e f

theorem slice_zero (I : Key) : Tendsto (freq (Slice I)) atTop (𝓝 0) := by
  let m := ((I.1*I.2.1*I.2.2^2:ℕ):ℤ)
  refine join_zero (sloped_zero m) (sloped_zero (-m)) ?_
  rintro n ⟨z,u,-,-,-,-,-,k,A,B,C,i,f,e,-⟩
  have r : k=m ∨ k= -m := Int.natAbs_eq_natAbs_iff.mp (by rw [e];exact (Int.natAbs_natCast _).symm)
  have y : Sloped k n := ⟨i,A,B,C,f.toEntry⟩
  rcases r with z|z
  · left;rwa [←z]
  right;rwa [←z]

theorem family_zero : Tendsto (freq Family) atTop (𝓝 0) :=
  covers major_sum bounded slice_zero (fun _ => partition)

def Swell (g n : ℕ) : Prop := ∃ m, Family m ∧ n=g^3*m

theorem dilation (g N : ℕ) : (bin (Swell g) N).card≤(bin Family (N/g^3)).card := by
  have e : bin (Swell g) N ⊆ (bin Family (N/g^3)).image (fun m => g^3*m) := by
    intro n i
    obtain ⟨h,m,j,rfl⟩ := mem_filter.mp i
    obtain ⟨u,v⟩ := mem_Icc.mp h
    have t : 0<g := by by_contra! q;simp [Nat.eq_zero_of_le_zero q] at u
    have l : 0< m := by by_contra! q;simp [Nat.eq_zero_of_le_zero q] at u
    exact mem_image.mpr ⟨m,mem_filter.mpr ⟨mem_Icc.mpr ⟨l,
      (Nat.le_div_iff_mul_le (by positivity)).mpr (by rwa [mul_comm])⟩,j⟩,rfl⟩
  exact (card_le_card e).trans card_image_le

theorem swell_zero (g : ℕ) : Tendsto (freq (Swell g)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds family_zero
    (freq_nonneg _) ?_
  intro N
  have h : bin Family (N/g^3) ⊆ bin Family N := by
    intro n i
    obtain ⟨j,k⟩ := mem_filter.mp i
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp j).1,
      (mem_Icc.mp j).2.trans (Nat.div_le_self _ _)⟩,k⟩
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ((dilation g N).trans (card_le_card h)))
    (by positivity)

theorem swell_bound (g N : ℕ) : freq (Swell g) N≤ (g:ℝ)^(-(3:ℝ)) := by
  have h : (bin (Swell g) N).card≤ N/g^3 :=
    (dilation g N).trans ((card_filter_le _ _).trans (by simp [Nat.card_Icc]))
  unfold freq
  rcases g.eq_zero_or_pos with rfl|p
  · simp at h
    simp [h]
  rcases N.eq_zero_or_pos with rfl|l
  · simp
  rw [Real.rpow_neg (by positivity),show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    div_le_iff₀ (by positivity),←div_eq_inv_mul,le_div_iff₀ (by positivity)]
  exact_mod_cast (Nat.mul_le_mul_right (g^3) h).trans (Nat.div_mul_le_self N _)

def Cubed (n : ℕ) := ∃ g, Swell g n

theorem cubed_zero : Tendsto (freq Cubed) atTop (𝓝 0) :=
  covers (Real.summable_nat_rpow.mpr (by norm_num : -(3:ℝ)< -1))
    swell_bound swell_zero (fun _ i => i)

#print axioms family_zero
#print axioms cubed_zero

end Density

end ThreeCubesResearch.Bridge.Reflect
end
