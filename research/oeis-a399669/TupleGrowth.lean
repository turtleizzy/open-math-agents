import TupleRootSieve
import TupleDenominator
import TupleDivisorLoss

namespace A399669.TupleSieve
open Finset Filter Real Topology MathlibNt.SieveTheory.LiuWeight

private lemma error_at_root (y : ℝ) (hy : 1≤y) (k : ℕ) (hk : k≤4) :
    ((y^16)^2+1)^3*(y^16)^2+(k:ℝ)*(2*y+1) ≤ 20*y^128 := by
  have h32 : 1≤y^32 := one_le_pow₀ hy
  have h128 : y≤y^128 := by simpa only [pow_one] using pow_le_pow_right₀ hy (by decide : 1≤128)
  have hk' : (k:ℝ)≤4 := by exact_mod_cast hk
  rw [←pow_mul,show 16*2=32 by decide]
  calc
    _ ≤ (2*y^32)^3*y^32+4*(2*y^128+y^128) := by
      apply add_le_add
      · gcongr;linarith
      · apply mul_le_mul hk' (by linarith) (by positivity) (by norm_num)
    _ = _ := by ring

private lemma log_pow_le_sqrt (k : ℕ) : ∀ᶠ N : ℕ in atTop, (log (N:ℝ))^k ≤ sqrt N := by
  have h := (isLittleO_log_rpow_rpow_atTop (k:ℝ) (by norm_num : (0:ℝ)<1/2)).bound zero_lt_one
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with N hN
  change ‖log (N:ℝ)^(k:ℝ)‖ ≤ 1*‖(N:ℝ)^(1/2:ℝ)‖ at hN
  rw [←sqrt_eq_rpow,Real.rpow_natCast] at hN
  simpa [Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),abs_of_nonneg (log_natCast_nonneg N)] using hN

set_option maxRecDepth 2048 in
/-- A pointwise dimension-three or dimension-four upper bound. The implicit
constant is independent of the shifts T and their discriminant D. -/
theorem tuple_uniform (k : ℕ) (hk : k=3 ∨ k=4) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop, ∀ (T : Finset ℕ) (D : ℕ),
      T.card=k → 0<D → (∀ Y, Good T D Y) →
      ((primeTuples T N).card:ℝ) ≤ C*divisorLoss D*N/(log N)^k := by
  obtain ⟨c,hc,hden⟩ := tuple_denominator k hk
  let Y (N : ℕ) := Nat.nthRoot 256 N
  have hY : Tendsto Y atTop atTop := tendsto_atTop.2 fun n =>
    (eventually_ge_atTop (n^256)).mono fun N hN => (Nat.le_nthRoot_iff (by decide : 256≠0)).2 hN
  refine ⟨256^k/c+20,by positivity,?_⟩
  filter_upwards [hY.eventually_ge_atTop 2,log_pow_le_sqrt k,eventually_ge_atTop (2:ℕ)] with N h2 hlog hN T D hT hD hgood
  let y : ℝ := Y N
  let x : ℝ := N
  let g := divisorLoss D
  let S := sieve T N D (Y N) (hgood _)
  let G := truncatedSelbergDenominator S ((Y N)^16)
  have hy : 1≤y := by dsimp [y];exact_mod_cast (show 1≤Y N by omega)
  have hx : 1<x := by dsimp [x];exact_mod_cast (show 1<N by omega)
  have hl := log_pos hx
  have hg1 : 1≤g := one_le_divisorLoss D
  have hg : 0<g := by linarith
  have hy256 : y^256≤x := by dsimp only [y,x,Y];exact_mod_cast (Nat.pow_nthRoot_le (a:=N) (.inl (by decide : 256≠0)))
  have hx256 : x≤(y+1)^256 := by dsimp only [y,x,Y];exact_mod_cast (Nat.lt_pow_nthRoot_add_one (by decide : 256≠0) N).le
  have hlogY : log x ≤ 256*log (y+1) := by simpa using log_le_log (by linarith : 0<x) hx256
  have hcut : 1≤(Y N)^16 := Nat.one_le_pow _ _ (by omega)
  have hG0 : 0<G := truncatedSelbergDenominator_pos S hcut
  have hmain : x/G ≤ (256^k/c)*g*x/(log x)^k := by
    have he : c*(log (y+1))^k ≤ G*g := by
      apply (div_le_iff₀ hg).1
      apply hden _ h2 D hD S
      intro p hp hd
      have hp' : p∈primes D (Y N) := mem_filter.2 ⟨hp,hd⟩
      exact ⟨dvd_prod_of_mem _ hp',hT ▸ card_le_prime_term T N D (Y N) p (hgood _) hp'⟩
    have hpow := pow_le_pow_left₀ hl.le hlogY k
    rw [mul_pow] at hpow
    rw [div_le_div_iff₀ hG0 (by positivity)]
    calc
      _ ≤ x*(256^k*(log (y+1))^k) := mul_le_mul_of_nonneg_left hpow (by linarith)
      _ = ((256^k/c)*x)*(c*(log (y+1))^k) := by field_simp
      _ ≤ ((256^k/c)*x)*(G*g) := mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by ring
  have hroot : y^128 ≤ sqrt x := (le_sqrt (by positivity) (by linarith)).2 (by rw [←pow_mul];exact hy256)
  have herr : ((y^16)^2+1)^3*(y^16)^2+(k:ℝ)*(2*y+1) ≤ 20*g*x/(log x)^k := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ (20*sqrt x)*sqrt x := by
        apply mul_le_mul _ hlog (by positivity) (by positivity)
        exact (error_at_root y hy k (by omega)).trans (by gcongr)
      _ = 20*x := by rw [mul_assoc,Real.mul_self_sqrt (by linarith : 0≤x)]
      _ ≤ 20*g*x := by gcongr;linarith
  have hb := primeTuples_selberg T N D (Y N) ((Y N)^16) (hgood _) hcut
  rw [hT] at hb
  push_cast at hb
  change ((primeTuples T N).card:ℝ)≤x/G+((y^16)^2+1)^3*(y^16)^2+(k:ℝ)*(2*y+1) at hb
  exact (hb.trans_eq (by ring : _ = x/G+(((y^16)^2+1)^3*(y^16)^2+(k:ℝ)*(2*y+1)))).trans
    ((add_le_add hmain herr).trans_eq (by ring))

/-- A polynomial bound on the discriminant permits just a fourth power of the
iterated logarithm, uniformly for all shift tuples. The exponent b is arbitrary. -/
theorem tuple_polyloglog (k b : ℕ) (hk : k=3 ∨ k=4) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop, ∀ (T : Finset ℕ) (D : ℕ),
      T.card=k → 0<D → D≤N^b → (∀ Y, Good T D Y) →
      ((primeTuples T N).card:ℝ) ≤ C*(1+log (log N))^4*N/(log N)^k := by
  obtain ⟨C,hC,hcount⟩ := tuple_uniform k hk
  obtain ⟨B,hB,hloss⟩ := divisorLoss_polyloglog b
  refine ⟨C*B,mul_pos hC hB,?_⟩
  filter_upwards [hcount,hloss] with N hc hl T D ht hd hb hg
  apply (hc T D ht hd hg).trans
  rw [mul_assoc C B]
  gcongr
  exact hl D hd hb

/-- Every fixed epsilon loss in the logarithmic exponent absorbs
discriminants of any fixed polynomial size. -/
theorem tuple_log_rpow (k b : ℕ) (hk : k=3 ∨ k=4) (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop, ∀ (T : Finset ℕ) (D : ℕ),
      T.card=k → 0<D → D≤N^b → (∀ Y, Good T D Y) →
      ((primeTuples T N).card:ℝ) ≤ C*N/(log N)^((k:ℝ)-ε) := by
  obtain ⟨C,hC,hcount⟩ := tuple_uniform k hk
  refine ⟨C,hC,?_⟩
  filter_upwards [hcount,divisorLoss_log_rpow b ε hε,eventually_ge_atTop (2:ℕ)] with N hc hl hN T D ht hd hb hg
  apply (hc T D ht hd hg).trans
  have hlog : 0<log (N:ℝ) := log_pos (by exact_mod_cast (show 1<N by omega))
  calc
    _ ≤ C*(log N)^ε*N/(log N)^k := by gcongr;exact hl D hd hb
    _ = _ := by
      rw [Real.rpow_sub hlog,Real.rpow_natCast]
      simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
      ring

end A399669.TupleSieve
#print axioms A399669.TupleSieve.tuple_uniform
#print axioms A399669.TupleSieve.tuple_polyloglog
#print axioms A399669.TupleSieve.tuple_log_rpow
