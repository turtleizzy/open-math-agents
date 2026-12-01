import PairTriangleGrid
import APAsymptotic

namespace A399669
open Filter Topology Real
namespace PairGrid

private lemma prime_scaled (m a : ℕ) (hm : 0 < m) (ha : a.Coprime m) {t : ℝ} (ht : 0≤t) :
    Tendsto (fun X : ℕ => ((primes m a (t*X)).card:ℝ)*(log X/X)) atTop (𝓝 (t*(m.totient:ℝ)⁻¹)) := by
  rcases ht.eq_or_lt with rfl|ht
  · simp [primes]
  let : NeZero m := ⟨hm.ne'⟩
  have hx : Tendsto (fun X : ℕ => t*X) atTop atTop :=
    tendsto_const_nhds.pos_mul_atTop ht tendsto_natCast_atTop_atTop
  have hfull := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop ha).comp hx
  have hlog := (tendsto_const_nhds (x:=log t)).div_atTop (tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have h1 := (hlog.const_add 1).inv₀ (by norm_num)
  rw [add_zero,inv_one] at h1
  have hr : Tendsto (fun X : ℕ => log X/log (t*X)) atTop (𝓝 1) := by
    apply h1.congr'
    filter_upwards [eventually_gt_atTop (1:ℕ),hx.eventually_gt_atTop 1] with X hX hbig
    have hX1 : 1<(X:ℝ) := by exact_mod_cast hX
    have hne := (log_pos hX1).ne'
    change (1+log t/log X)⁻¹=log X/log (t*X)
    rw [log_mul ht.ne' (by positivity)]
    have he : 1+log t/log X=(log t+log X)/log X := by field_simp [hne];ring
    rw [he,inv_div]
  have h := (hfull.mul hr).const_mul t
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1:ℕ),hx.eventually_gt_atTop 1] with X hX hbig
  have hX0 : (X:ℝ)≠0 := by exact_mod_cast (show X≠0 by omega)
  have hlog' := (log_pos hbig).ne'
  change t*(((primes m a (t*X)).card:ℝ)*log (t*X)/(t*X)*(log X/log (t*X)))=_
  field_simp

private lemma band_scaled (m a J i : ℕ) (hm : 0 < m) (ha : a.Coprime m) (hJ : 0<J) :
    Tendsto (fun X : ℕ => ((band m a J i X).card:ℝ)*(log X/X)) atTop (𝓝 ((m.totient:ℝ)⁻¹/J)) := by
  let d := (m.totient:ℝ)⁻¹
  have h := (prime_scaled m a hm ha (by positivity : 0≤((i+1:ℕ):ℝ)/J)).sub
    (prime_scaled m a hm ha (by positivity : 0≤(i:ℝ)/J))
  have hsc : ((i+1:ℕ):ℝ)/J*d-(i:ℝ)/J*d=d/J := by push_cast; ring
  rw [show ((i+1:ℕ):ℝ)/J*(m.totient:ℝ)⁻¹-(i:ℝ)/J*(m.totient:ℝ)⁻¹=(m.totient:ℝ)⁻¹/J from hsc] at h
  apply h.congr
  intro X
  have hsub := band_subset m a J i X
  rw [band,Finset.card_sdiff_of_subset hsub,Nat.cast_sub (Finset.card_le_card hsub)]
  change _-_=(_-_)*_
  unfold point
  ring

private lemma rectangle_scaled (m u v J i j : ℕ) (hm : 0 < m) (hu : u.Coprime m) (hv : v.Coprime m)
    (hJ : 0<J) :
    Tendsto (fun X : ℕ => ((rectangle m u v J i j X).card:ℝ)*(log X/X)^2) atTop
      (𝓝 ((m.totient:ℝ)⁻¹^2/J^2*j)) := by
  have h := (band_scaled m u J i hm hu hJ).mul (prime_scaled m v hm hv (by positivity : 0≤(j:ℝ)/J))
  convert h using 1
  · funext X
    have hc : (rectangle m u v J i j X).card=(band m u J i X).card*(primes m v (point J j X)).card :=
      Finset.card_product _ _
    rw [hc,Nat.cast_mul,point]
    ring
  · ring_nf

private lemma staircase_scaled (m u v J : ℕ) (j : ℕ → ℕ) (hm : 0 < m)
    (hu : u.Coprime m) (hv : v.Coprime m) (hJ : 0<J) :
    Tendsto (fun X : ℕ => (∑ i∈Finset.range J,((rectangle m u v J i (j i) X).card:ℝ))*(log X/X)^2)
      atTop (𝓝 ((m.totient:ℝ)⁻¹^2/J^2*∑ i∈Finset.range J,(j i:ℝ))) := by
  simp only [Finset.sum_mul,Finset.mul_sum]
  exact tendsto_finsetSum _ (fun i _ => rectangle_scaled m u v J i (j i) hm hu hv hJ)

private lemma staircase_sums {J : ℕ} (hJ : 0<J) :
    (∑ i∈Finset.range J,((J-(i+1):ℕ):ℝ))=(J:ℝ)*(J-1)/2 ∧
    (∑ i∈Finset.range J,((J-i:ℕ):ℝ))=(J:ℝ)*(J+1)/2 := by
  have hi : (∑ i∈Finset.range J,(i:ℝ))*2=(J:ℝ)*(J-1) := by
    have hh : (∑ i∈Finset.range J,(i:ℝ))*2=(J:ℝ)*((J-1:ℕ):ℝ) := by
      have h := congrArg (fun z : ℕ => (z:ℝ)) (Finset.sum_range_id_mul_two J)
      simpa only [Nat.cast_mul,Nat.cast_sum,Nat.cast_ofNat] using h
    rwa [Nat.cast_sub hJ,Nat.cast_one] at hh
  constructor
  · calc
      _ = ∑ i∈Finset.range J,((J:ℝ)-1-i) := Finset.sum_congr rfl (fun i h => by rw [Nat.cast_sub (Finset.mem_range.1 h)];push_cast;ring)
      _ = _ := by rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul];linarith
  · calc
      _ = ∑ i∈Finset.range J,((J:ℝ)-i) := Finset.sum_congr rfl (fun i h => by rw [Nat.cast_sub (Finset.mem_range.1 h).le])
      _ = _ := by rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul];linarith

/-- At cutoff X the normalized triangle count converges to half the density
of the enclosing square. The two staircase areas differ by one mesh width. -/
theorem triangle_cutoff (m u v : ℕ) (hm : 0 < m) (hu : u.Coprime m) (hv : v.Coprime m) :
    Tendsto (fun X : ℕ => ((pairTriangle m u v X).card:ℝ)*(log X/X)^2)
      atTop (𝓝 ((m.totient:ℝ)⁻¹^2/2)) := by
  let d := (m.totient:ℝ)⁻¹
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨J,hbig⟩ := exists_nat_gt (max 1 (d^2/(2*ε)))
  have hJr : 0<(J:ℝ) := (by positivity : (0:ℝ)<1).trans ((le_max_left ..).trans_lt hbig)
  have hJ : 0<J := by exact_mod_cast hJr
  have hsmall : d^2/(2*(J:ℝ))<ε := by
    apply (div_lt_iff₀ (by positivity)).2
    have hh := (div_lt_iff₀ (by positivity : 0<2*ε)).1 ((le_max_right ..).trans_lt hbig)
    linarith
  have hl := staircase_scaled m u v J (fun i => J-(i+1)) hm hu hv hJ
  have hh := staircase_scaled m u v J (fun i => J-i) hm hu hv hJ
  rw [(staircase_sums hJ).1] at hl
  rw [(staircase_sums hJ).2] at hh
  have hla : d^2/J^2*((J:ℝ)*(J-1)/2)=d^2/2-d^2/(2*J) := by field_simp
  have hha : d^2/J^2*((J:ℝ)*(J+1)/2)=d^2/2+d^2/(2*J) := by field_simp
  filter_upwards [(tendsto_order.1 hl).1 (d^2/2-ε) (by change _<d^2/_*_ ; rw [hla];linarith),
    (tendsto_order.1 hh).2 (d^2/2+ε) (by change d^2/_*_<_;rw [hha];linarith)] with X h1 h2
  obtain ⟨hL,hH⟩ := rectangle_bounds m u v J X hJ
  have h1' := mul_le_mul_of_nonneg_right
    (show (∑ i∈Finset.range J,((rectangle m u v J i (J-(i+1)) X).card:ℝ))≤(pairTriangle m u v X).card by
      exact_mod_cast hL) (sq_nonneg (log X/X))
  have h2' := mul_le_mul_of_nonneg_right
    (show ((pairTriangle m u v X).card:ℝ)≤∑ i∈Finset.range J,((rectangle m u v J i (J-i) X).card:ℝ) by
      exact_mod_cast hH) (sq_nonneg (log X/X))
  change |((pairTriangle m u v X).card:ℝ)*(log X/X)^2-d^2/2|<ε
  rw [abs_lt]
  constructor <;> linarith

private lemma normalized_shift :
    Tendsto (fun X : ℕ => (((2*X+2:ℕ):ℝ)/X)*(log X/log ((2*X+2:ℕ):ℝ))) atTop (𝓝 2) := by
  let T (X : ℕ) : ℝ := ((2*X+2:ℕ):ℝ)
  have hr : Tendsto (fun X : ℕ => T X/X) atTop (𝓝 2) := by
    have hh := (tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).const_add 2
    rw [add_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with X hX
    change 2+2/(X:ℝ)=T X/X
    dsimp [T]
    push_cast
    field_simp [show (X:ℝ)≠0 by exact_mod_cast hX.ne']
  have hz := (hr.log (by norm_num)).div_atTop (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hh := (hz.const_add 1).inv₀ (by norm_num)
  rw [add_zero,inv_one] at hh
  have hl : Tendsto (fun X : ℕ => log X/log (T X)) atTop (𝓝 1) := by
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (1:ℕ)] with X hX
    have hTx : 1<T X := by dsimp [T];exact_mod_cast (show 1<2*X+2 by omega)
    have hx : 1<(X:ℝ) := by exact_mod_cast hX
    change (1+log (T X/X)/log X)⁻¹=log X/log (T X)
    rw [log_div (by positivity) (by positivity)]
    field_simp [(log_pos hx).ne',(log_pos hTx).ne']
    ring
  simpa only [mul_one] using hr.mul hl

end PairGrid

/-- For fixed reduced classes u and v modulo m, the number of ordered prime
pairs with p+q ≤ 2X+2 is asymptotic to 2X²/(φ(m)² log² X). -/
theorem pairTriangle_asymptotic (m u v : ℕ) (hm : 0 < m) (hu : u.Coprime m) (hv : v.Coprime m) :
    Tendsto (fun X : ℕ => ((pairTriangle m u v (2*X+2)).card:ℝ)*(log X/X)^2) atTop
      (𝓝 (2*(m.totient:ℝ)⁻¹^2)) := by
  have ht : Tendsto (fun X : ℕ => 2*X+2) atTop atTop :=
    tendsto_atTop.2 fun N => (eventually_ge_atTop N).mono (fun X hx => by omega)
  have hh := ((PairGrid.triangle_cutoff m u v hm hu hv).comp ht).mul (PairGrid.normalized_shift.pow 2)
  convert hh.congr' ?_ using 1
  · ring_nf
  filter_upwards [eventually_gt_atTop (1:ℕ)] with X hX
  have hx : 1<((2*X+2:ℕ):ℝ) := by exact_mod_cast (show 1<2*X+2 by omega)
  change ((pairTriangle m u v (2*X+2)).card:ℝ)*(log ((2*X+2:ℕ):ℝ)/((2*X+2:ℕ):ℝ))^2*
    ((((2*X+2:ℕ):ℝ)/X)*(log X/log ((2*X+2:ℕ):ℝ)))^2=_
  have cancel (A B C D E : ℝ) (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0) :
      A*(B/C)^2*((C/D)*(E/B))^2=A*(E/D)^2 := by field_simp
  exact cancel _ _ _ _ _ (log_pos hx).ne' (by positivity)
    (by exact_mod_cast (show X≠0 by omega))


end A399669

#print axioms A399669.PairGrid.triangle_cutoff
#print axioms A399669.pairTriangle_asymptotic
