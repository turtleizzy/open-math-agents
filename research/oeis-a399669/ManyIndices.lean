import ScaledGrowth
import EveryClassCounts

namespace A399669
open Filter

/-- Indices of the prescribed progression that have many new summands. -/
def richIndices (s m a X : ℕ) : Finset ℕ :=
  (Finset.range (X+1)).filter fun n => n ≡ a [MOD m] ∧ n^s < (counts n).card^(s+1)

/-- At every sufficiently large geometric scale, the total number of new prime
summands in a fixed progression is bounded below by the product of two
prime-progression counts. -/
theorem mass_growth (U m a B : ℕ) (hU : 2 ≤ U) (hm : 0 < m) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop,
      c*((U:ℝ)^k*(U:ℝ)^k) ≤
        ((∑ n ∈ ((Finset.range ((2*U)^k+1)).filter fun n => B < n ∧ n ≡ a [MOD m]),
          (counts n).card : ℕ) : ℝ) := by
  let V := 2*U
  have growth (m a C : ℕ) (hm : 0 < m) (ha : a.Coprime m) :=
    prime_growth_general U m a C hU hm ha
  let M := 2 * m
  have hM : 0 < M := by dsimp [M]; omega
  obtain ⟨x,y,hx,hy,hxy⟩ := even_unit_sum m a hm
  obtain ⟨r, hr, hrp⟩ := Nat.exists_infinite_primes (M + 3)
  have hc : M.Coprime r := (hrp.coprime_iff_not_dvd.mpr (by
    intro hd; have := Nat.le_of_dvd hM hd; omega)).symm
  let z := Nat.chineseRemainder hc y 2
  have hc2 : (2 : ℕ).Coprime r := (hrp.coprime_iff_not_dvd.mpr (by
    intro hd; have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega)).symm
  have hu : (z : ℕ).Coprime (M * r) := Nat.coprime_mul_iff_right.mpr
    ⟨z.property.1.gcd_eq.trans hy, z.property.2.gcd_eq.trans hc2⟩
  obtain ⟨c,hcpos,hc'⟩ := growth M x (2 * B + 2 * a + 4) hM hx
  obtain ⟨d,hdpos,hd'⟩ := growth (M * r) z (r + 2) (Nat.mul_pos hM hrp.pos) hu
  refine ⟨c*d,mul_pos hcpos hdpos,?_⟩
  filter_upwards [hc',hd'] with k hcL hdL
  let P := primes_through M x (2 * B + 2 * a + 4) (V^k)
  let Q := primes_through (M * r) z (r + 2) (V^k)
  have hPm (p : ℕ) (hp : p∈P) : p ≤ V^k ∧ p.Prime ∧ p ≡ x [MOD M] ∧ 2 * B + 2 * a + 4 < p := by
    simpa [P,primes_through,Nat.lt_succ_iff] using hp
  have hQm (q : ℕ) (hq : q∈Q) : q ≤ V^k ∧ q.Prime ∧ q ≡ z [MOD M * r] ∧ r + 2 < q := by
    simpa [Q,primes_through,Nat.lt_succ_iff] using hq
  have hqcond (q : ℕ) (hq : q∈Q) : q.Prime ∧ 2 < q ∧ ¬ (q - 2).Prime ∧ q ≤ V^k := by
    obtain ⟨hqX,hqP,hqz,hqr⟩ := hQm q hq
    have hmod := (hqz.of_dvd (dvd_mul_left r M)).trans z.property.2
    have hdvd := (Nat.modEq_iff_dvd' (by omega : 2 ≤ q)).mp hmod.symm
    refine ⟨hqP,by omega,?_,hqX⟩
    intro hpr
    rcases hpr.eq_one_or_self_of_dvd r hdvd with hh|hh <;> omega
  have hcard := prime_pairs_le_mass P Q (fun p hp => ⟨(hPm p hp).2.1,(hPm p hp).2.2.2,(hPm p hp).1⟩)
    hqcond (fun p hp q hq => ((hPm p hp).2.2.1.add
      (((hQm q hq).2.2.1.of_dvd (dvd_mul_right M r)).trans z.property.1)).trans hxy)
  change c * (U:ℝ)^k ≤ (P.card : ℝ) at hcL
  change d * (U:ℝ)^k ≤ (Q.card : ℝ) at hdL
  have hmul := mul_le_mul hcL hdL (by positivity) (by positivity)
  calc
    (c*d)*((U:ℝ)^k*(U:ℝ)^k) = (c*(U:ℝ)^k)*(d*(U:ℝ)^k) := by ring
    _ ≤ (P.card : ℝ)*Q.card := hmul
    _ ≤ _ := by exact_mod_cast hcard


private theorem mass_le_threshold (s m a X K : ℕ) (hX : X^s ≤ K^(s+1)) :
    (∑ n ∈ ((Finset.range (X+1)).filter fun n => 0 < n ∧ n ≡ a [MOD m]), (counts n).card)
      ≤ (X+1)*K + (richIndices s m a X).card*(2*X) := by
  classical
  let I := (Finset.range (X+1)).filter fun n => 0 < n ∧ n ≡ a [MOD m]
  let G := richIndices s m a X
  have hb (n : ℕ) (hn : n∈I) : (counts n).card ≤ K + if n∈G then 2*X else 0 := by
    obtain ⟨hr,_,hm⟩ := Finset.mem_filter.mp hn
    have hle : n ≤ X := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
    by_cases hgood : n∈G
    · rw [if_pos hgood]
      have hc : (counts n).card ≤ 2*n := by
        unfold counts
        exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
      omega
    · rw [if_neg hgood, Nat.add_zero]
      have bad : (counts n).card^(s+1) ≤ n^s := by
        by_contra! hh
        exact hgood (Finset.mem_filter.mpr ⟨hr,hm,hh⟩)
      exact (Nat.pow_le_pow_iff_left (by omega : s+1≠0)).mp
        (bad.trans ((Nat.pow_le_pow_left hle s).trans hX))
  have hI : I.card ≤ X+1 := (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  have hIG : (I.filter (·∈G)).card ≤ G.card :=
    Finset.card_le_card fun _ h => (Finset.mem_filter.mp h).2
  change (∑ n ∈ I, (counts n).card) ≤ (X+1)*K+G.card*(2*X)
  calc
    _ ≤ ∑ n ∈ I, (K + if n∈G then 2*X else 0) := Finset.sum_le_sum hb
    _ = I.card*K + (I.filter (·∈G)).card*(2*X) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right K hI) (Nat.mul_le_mul_right _ hIG)

/-- In every fixed residue class, the number of indices through X whose count
exceeds n^(s/(s+1)) itself exceeds X^(s/(s+1)) for every sufficiently large X. -/
theorem many_near_linear_every_class (s m a : ℕ) (hm : 0 < m) :
    ∀ᶠ X : ℕ in atTop, X^s < (richIndices s m a X).card^(s+1) := by
  let U := 2^(2*s+2)
  let V := 2*U
  let W := V^(s+1)
  have hU : 2 ≤ U := by
    change 2^1 ≤ 2^(2*s+2)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hV : 2 ≤ V := by dsimp [V]; omega
  have hW : 1 < W := one_lt_pow₀ (by omega : 1 < V) (by omega)
  have gap : V^(s+1+s) < U^(2*(s+1)) := by
    have hlt : 2^(s+1+s) < U := Nat.pow_lt_pow_right (by decide) (by omega)
    dsimp [V]
    rw [show 2*(s+1)=s+1+s+1 by omega, pow_succ, mul_pow, Nat.mul_comm (U^(s+1+s)) U]
    exact Nat.mul_lt_mul_of_pos_right hlt (by positivity)
  obtain ⟨c,hc,hMass⟩ := mass_growth U m a 0 hU hm
  let lo : ℝ := (U:ℝ)^(2*(s+1))
  let hi : ℝ := (V:ℝ)^(s+1+s)
  have hvpos : (0:ℝ) < V := by exact_mod_cast (by omega : 0 < V)
  have hhipos : 0 < hi := by dsimp [hi]; positivity
  have hgap : hi < lo := by dsimp [lo,hi]; exact_mod_cast gap
  have hbig : ∀ᶠ j : ℕ in atTop, (4*(V:ℝ)^s)/c < (lo/hi)^j :=
    (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hhipos).mpr hgap)).eventually_gt_atTop _
  have ht : Tendsto (fun j : ℕ => (s+1)*j) atTop atTop :=
    tendsto_atTop_mono (fun j => by simpa using Nat.mul_le_mul_right j (by omega : 1 ≤ s+1)) tendsto_id
  have hgeom : ∀ᶠ j : ℕ in atTop, V^(s*(j+1)) < (richIndices s m a (W^j)).card := by
    filter_upwards [ht.eventually hMass,hbig] with j hj hlarge
    by_contra! hsmall
    let X := W^j
    let K := V^(s*(j+1))
    have eX : X=V^((s+1)*j) := by dsimp [X,W]; rw [pow_mul]
    have eK : K=V^(s*j)*V^s := by simp [K,Nat.mul_add,pow_add]
    have hX1 : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
    have hcut : X^s ≤ K^(s+1) := by
      dsimp [X,W,K]; simp only [← pow_mul]
      apply Nat.pow_le_pow_right (by omega)
      rw [show (s+1)*j*s=s*j*(s+1) by ring]
      apply Nat.mul_le_mul_right
      exact Nat.mul_le_mul_left s (by omega)
    have hu := mass_le_threshold s m a X K hcut
    have hu' : (∑ n ∈ ((Finset.range (X+1)).filter fun n => 0 < n ∧ n ≡ a [MOD m]), (counts n).card)
        ≤ 4*(X*K) := by
      have hs : (richIndices s m a X).card*(2*X) ≤ K*(2*X) := Nat.mul_le_mul_right _ hsmall
      have hk : K ≤ X*K := by simpa using Nat.mul_le_mul_right K hX1
      nlinarith only [hu,hs,hk]
    have hl : c*lo^j ≤ 4*((X:ℝ)*K) := by
      have he : lo^j = (U:ℝ)^((s+1)*j)*(U:ℝ)^((s+1)*j) := by
        dsimp [lo]; rw [← pow_add,← pow_mul]; congr 1; ring
      rw [he]
      change c*(_*_) ≤ _ at hj
      apply le_trans hj
      conv_lhs => rw [show (2*U)^((s+1)*j)=X from eX.symm]
      exact_mod_cast hu'
    have eh : (X:ℝ)*K = hi^j*(V:ℝ)^s := by
      rw [eX,eK]; push_cast; dsimp [hi]
      rw [← mul_assoc,←pow_add,← pow_mul]
      ring_nf
    rw [eh] at hl
    rw [div_pow,div_lt_div_iff₀ hc (pow_pos hhipos j)] at hlarge
    linarith
  obtain ⟨J,hJ⟩ := eventually_atTop.mp hgeom
  filter_upwards [eventually_ge_atTop (W^J)] with X hX
  have hXpos : X≠0 := by have := Nat.one_le_pow J W (by omega); omega
  let j := Nat.log W X
  have hj : J ≤ j := Nat.le_log_of_pow_le hW hX
  have hxlo : W^j ≤ X := Nat.pow_log_le_self W hXpos
  have hxhi : X < W^(j+1) := Nat.lt_pow_succ_log_self hW X
  have hcard : (richIndices s m a (W^j)).card ≤ (richIndices s m a X).card := by
    apply Finset.card_le_card
    intro n hn
    obtain ⟨hr,h⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega),h⟩
  calc
    X^s ≤ (W^(j+1))^s := Nat.pow_le_pow_left hxhi.le _
    _ = (V^(s*(j+1)))^(s+1) := by dsimp [W]; simp only [←pow_mul]; congr 1; ring
    _ < _ := Nat.pow_lt_pow_left (lt_of_lt_of_le (hJ j hj) hcard) (by omega)

end A399669

#print axioms A399669.many_near_linear_every_class
