import DensityRows
import Practical

namespace SomuTran.Density

private lemma prime_power_practical {c ℓ : ℕ} (hpr : Nat.IsPractical c) (hc0 : 0 < c) (hl0 : 0 < ℓ)
    (hsmall : ℓ ≤ (∑ d ∈ c.divisors,d)+1) (j : ℕ) : Nat.IsPractical (c*ℓ^j) := by
  induction j with
  | zero => simpa using hpr
  | succ j ih =>
    rw [pow_succ,←mul_assoc]
    apply A373687.practical_mul ih hl0
    have hsub : c.divisors ⊆ (c*ℓ^j).divisors := by
      intro x hx
      exact Nat.mem_divisors.2 ⟨(Nat.dvd_of_mem_divisors hx).trans (dvd_mul_right ..),
        (Nat.mul_pos hc0 (pow_pos hl0 _)).ne'⟩
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun d:ℕ=>d) hsub (by simp)
    omega

private lemma practical_product_bound {C : ℕ} (hC : 0 < C) (hpr : Nat.IsPractical C)
    (Q : Finset ℕ) (hQ : ∀ p ∈ Q,p.Prime ∧ p ≤ C ∧ C.Coprime p) :
    Nat.IsPractical (C*∏ p∈Q,p) ∧
      C*(∏ p∈Q,(p+1)) ≤ ∑ d ∈ (C*∏ p∈Q,p).divisors,d := by
  classical
  induction Q using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,mul_one]
    exact ⟨hpr,Finset.single_le_sum (f:=fun d : ℕ => d) (fun d _ => Nat.zero_le d)
      (Nat.mem_divisors.2 ⟨dvd_rfl,hC.ne'⟩)⟩
  | @insert p Q hn ih =>
    obtain ⟨pp,hle,hc⟩ := hQ p (by simp)
    have hrest (i) (hi : i∈Q) := hQ i (Finset.mem_insert_of_mem hi)
    obtain ⟨hpr',hsum⟩ := ih hrest
    have hpQ : (∏ i∈Q,i).Coprime p := Nat.Coprime.prod_left fun i hi =>
      (hrest i hi).1.coprime_iff_not_dvd.2 (fun h => hn (((Nat.prime_dvd_prime_iff_eq (hrest i hi).1 pp).1 h) ▸ hi))
    have hC' : C ≤ C*∏ i∈Q,(i+1) := Nat.le_mul_of_pos_right _ (Finset.prod_pos fun i _ => Nat.zero_lt_succ i)
    rw [Finset.prod_insert hn,Finset.prod_insert hn,←mul_assoc,mul_right_comm C p]
    refine ⟨A373687.practical_mul hpr' pp.pos (Nat.le_succ_of_le ((hle.trans hC').trans hsum)),?_⟩
    rw [(hc.mul_left hpQ).sum_divisors_mul,pp.divisors]
    simpa [Finset.sum_insert,pp.ne_one.symm,add_comm 1 p,mul_assoc,mul_left_comm,mul_comm] using
      Nat.mul_le_mul_right (p+1) hsum

private lemma select_scale {s n y q c ℓ : ℕ} (hs : 4 ≤ s) (_hy : 1 ≤ y)
    (hq : 0 < q) (hc0 : 0 < c) (hl2 : 2 ≤ ℓ) (hc : c ≤ ℓ*y)
    (hlo : 2*s*(ℓ*y*q)^2 < n) :
    ∃ j : ℕ, y ≤ c*ℓ^j ∧ 2*s*(c*ℓ^j*q)^2 < n ∧ n ≤ (2*s*ℓ^2)*(c*ℓ^j*q)^2 := by
  let M (v : ℕ) := c*ℓ^v*q
  have hl0 : 0 < ℓ := by omega
  have HM (v : ℕ) : 0 < M v := Nat.mul_pos (Nat.mul_pos hc0 (pow_pos hl0 v)) hq
  have hex : ∃ v : ℕ, n ≤ 2*s*(M v)^2 := by
    refine ⟨n,?_⟩
    have hle : n ≤ ℓ^n := (Nat.lt_two_pow_self (n:=n)).le.trans (Nat.pow_le_pow_left (by omega) n)
    have hM : n ≤ M n := hle.trans ((Nat.le_mul_of_pos_left _ hc0).trans (Nat.le_mul_of_pos_right _ hq))
    have h1 := Nat.le_mul_of_pos_right (M n) (HM n)
    have h2 := Nat.le_mul_of_pos_left ((M n)^2) (by omega : 0 < 2*s)
    nlinarith
  have hnn : Nat.find hex ≠ 0 := by
    intro he
    have hh := Nat.find_spec hex
    rw [he] at hh
    dsimp [M] at hh
    simp only [mul_one] at hh
    have hle : 2*s*(c*q)^2 ≤ 2*s*(ℓ*y*q)^2 := by gcongr
    omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hnn
  have hmin := Nat.lt_of_not_ge (Nat.find_min hex (by omega : j < Nat.find hex))
  have htop := Nat.find_spec hex
  rw [hj] at htop
  have hnext : M (j+1) = ℓ*(c*ℓ^j*q) := by
    dsimp [M]
    rw [pow_succ]
    ring
  have hupper : n ≤ 2*s*(ℓ*(c*ℓ^j*q))^2 := by rwa [hnext] at htop
  refine ⟨j,?_,hmin,by nlinarith only [hupper]⟩
  by_contra! hsmall
  have hcontr : 2*s*(ℓ*(c*ℓ^j*q))^2 ≤ 2*s*(ℓ*y*q)^2 := by rw [mul_assoc ℓ y q];gcongr
  omega

/-- A seed grows whenever the dilation prime admits a root at every power. -/
theorem many_of_seed_lifts {s a b n y K ℓ c : ℕ} (hs : 4 ≤ s) (hA : s-2=2*a) (hB : s-4=2*b)
    (hab : a=b+1) (pl : ℓ.Prime) (hlifts : ∀ j, 1 ≤ Nat.card (Roots a b n (ℓ^j))) (hc0 : 0 < c) (hcl : c.Coprime ℓ)
    (hprc : Nat.IsPractical c) (hdivsum : ℓ ≤ (∑ d ∈ c.divisors,d)+1)
    (hseed : 1 ≤ Nat.card (Roots a b n c)) (hy : 1 ≤ y) (hcy : c ≤ ℓ*y)
    (Q : Finset ℕ) (hQ : ∀ p∈Q,Good s n p ∧ p ≤ y ∧ c.Coprime p ∧ ℓ.Coprime p)
    (hlo : 2*s*(ℓ*y*∏ p∈Q,p)^2 < n)
    (habund : max (2*s*ℓ^2) K*(∏ p∈Q,p) ≤ ∏ p∈Q,(p+1)) :
    ManyRepresentations s K n := by
  classical
  have hq := Finset.prod_pos fun p hp => (hQ p hp).1.1.pos
  obtain ⟨j,hscale,hlo',hhi⟩ := select_scale hs hy hq hc0 pl.two_le hcy hlo
  let C := c*ℓ^j
  let M := C*∏ p∈Q,p
  have hl0 := pl.pos
  have hC : 0 < C := Nat.mul_pos hc0 (pow_pos hl0 _)
  have hM : 0 < M := Nat.mul_pos hC hq
  have hcop (p) (hp : p∈Q) : C.Coprime p := by
    obtain ⟨_,_,hcp,hlp⟩ := hQ p hp
    exact hcp.mul_left (hlp.pow_left j)
  have hsmall : 2^Q.card ≤ ((Finset.range (2*M)).filter (fun k => ordinary s k ≡ n [MOD M])).card := by
    apply (roots_product a b n C Q _ _).trans (ordinary_indices hM (by decide : 0 < 1) (by decide) ?_)
    · rw [show C=c*ℓ^j by rfl,roots_mul _ _ _ (hcl.pow_right j)]
      exact Nat.mul_pos hseed (hlifts j)
    · intro p hp
      exact ⟨(hQ p hp).1.1,hcop p hp,local_of_good (hQ p hp).1 (Or.inr rfl) hB.symm (by rw [hA];ring)⟩
    · intro u
      simpa using ordinary_even hA hB (by omega) u
  obtain ⟨hpr,hsum⟩ := practical_product_bound hC (prime_power_practical hprc hc0 pl.pos hdivsum j) Q
    (fun p hp => ⟨(hQ p hp).1.1,(hQ p hp).2.1.trans hscale,hcop p hp⟩)
  have hinflate : (2*s*ℓ^2)*(∏ p∈Q,p) ≤ ∏ p∈Q,(p+1) :=
    (Nat.mul_le_mul_right _ (le_max_left _ _)).trans habund
  have hcut : n ≤ M*(∑ d ∈ M.divisors,d) := by
    apply hhi.trans
    calc
      _ = M*(C*((2*s*ℓ^2)*(∏ p∈Q,p))) := by dsimp [M,C];ring
      _ ≤ M*(C*(∏ p∈Q,(p+1))) := by gcongr
      _ ≤ _ := Nat.mul_le_mul_left M hsum
  have HK : K ≤ 2^Q.card := by
    apply Nat.le_of_mul_le_mul_right _ hq
    apply ((Nat.mul_le_mul_right _ (le_max_right _ _)).trans habund).trans
    rw [← Finset.prod_const,← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod' (fun p hp => by have := (hQ p hp).1.1.pos;omega)
  refine ⟨_,HK.trans hsmall,?_⟩
  intro k hk
  obtain ⟨hkr,hcong⟩ := Finset.mem_filter.mp hk
  have hkM : k < 2*M := Finset.mem_range.mp hkr
  have hpoly : ordinary s k ≤ 2*s*M^2 := by
    unfold ordinary
    apply Nat.div_le_of_le_mul
    calc
      _ ≤ k*((s-2)*k) := Nat.mul_le_mul_left _ (Nat.sub_le ..)
      _ ≤ k*(s*k) := by gcongr;omega
      _ = s*k^2 := by ring
      _ ≤ s*(2*M)^2 := by gcongr
      _ = _ := by ring
  change 2*s*M^2 < n at hlo'
  have hpos : 0 < n-ordinary s k := by omega
  obtain ⟨u,hu⟩ := (Nat.modEq_iff_dvd' (by omega : ordinary s k ≤ n)).1 hcong
  have hu0 : 0 < u := by cases u with | zero => simp at hu;omega | succ u => omega
  have hlu : u ≤ ∑ d ∈ M.divisors,d := Nat.le_of_mul_le_mul_left
    ((hu ▸ Nat.sub_le n (ordinary s k)).trans hcut) hM
  refine ⟨n-ordinary s k,hpos,hu ▸ A373687.practical_mul hpr hu0 hlu.step,?_⟩
  rw [← ordinary_eq_polygonalNumber hs]
  omega

lemma all_roots_of_dvd {a b ℓ : ℕ} (hab : a=b+1) (pl : ℓ.Prime) (hla : ℓ ∣ a) (n j : ℕ) :
    1 ≤ Nat.card (Roots a b n (ℓ^j)) := by
  apply one_root_pow _ _ _ _ _ pl.ne_zero
  intro z
  obtain ⟨w,hw⟩ := hla
  refine ⟨-(w:ℤ)*(z-1),1,?_⟩
  have h : (a:ℤ)=(ℓ:ℤ)*w := by exact_mod_cast hw
  have h' : (a:ℤ)=(b:ℤ)+1 := by exact_mod_cast hab
  linear_combination h*(z-1) + h'

/-- An arbitrary bounded practical seed with one polygonal root can grow along any prime
dividing the even-order polygonal quadratic coefficient, while independent good primes
supply multiplicity and inflate the divisor sum. -/
theorem many_of_seed {s a b n y K ℓ c : ℕ} (hs : 4 ≤ s) (hA : s-2=2*a) (hB : s-4=2*b)
    (hab : a=b+1) (pl : ℓ.Prime) (hla : ℓ ∣ a) (hc0 : 0 < c) (hcl : c.Coprime ℓ)
    (hprc : Nat.IsPractical c) (hdivsum : ℓ ≤ (∑ d ∈ c.divisors,d)+1)
    (hseed : 1 ≤ Nat.card (Roots a b n c)) (hy : 1 ≤ y) (hcy : c ≤ ℓ*y)
    (Q : Finset ℕ) (hQ : ∀ p∈Q,Good s n p ∧ p ≤ y ∧ c.Coprime p)
    (hlo : 2*s*(ℓ*y*∏ p∈Q,p)^2 < n)
    (habund : max (2*s*ℓ^2) K*(∏ p∈Q,p) ≤ ∏ p∈Q,(p+1)) :
    ManyRepresentations s K n := by
  apply many_of_seed_lifts hs hA hB hab pl _ hc0 hcl hprc hdivsum hseed hy hcy Q _ hlo habund
  · intro j
    exact all_roots_of_dvd hab pl hla n j
  · intro p hp
    obtain ⟨hg,hy',hc⟩ := hQ p hp
    refine ⟨hg,hy',hc,(Nat.coprime_primes pl hg.1).2 (fun he => ?_)⟩
    exact hg.2.2.1 (he ▸ (hA ▸ dvd_mul_of_dvd_right hla 2))

end SomuTran.Density

#print axioms SomuTran.Density.many_of_seed
