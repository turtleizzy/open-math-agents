import HeptagonalScales

namespace A336431.Seven

private structure Row where
  a : ℕ
  b : ℕ
  c : ℕ

private def Row.m (r : Row) := 2^r.a*5^r.b*7^r.c

private def Row.divsum (r : Row) :=
  (∑ i ∈ Finset.range (r.a+1),2^i)*
  (∑ i ∈ Finset.range (r.b+1),5^i)*
  (∑ i ∈ Finset.range (r.c+1),7^i)

private lemma divsum_eq (r : Row) : sigma r.m=r.divsum := by
  let h25 := ((by decide : Nat.Coprime 2 5).pow_left r.a).pow_right r.b
  let h27 := ((by decide : Nat.Coprime 2 7).pow_left r.a).pow_right r.c
  let h57 := ((by decide : Nat.Coprime 5 7).pow_left r.b).pow_right r.c
  rw [sigma,Row.m,(h27.mul_left h57).sum_divisors_mul,h25.sum_divisors_mul]
  simp [Row.divsum,Nat.sum_divisors_prime_pow (by decide : Nat.Prime 2),
    Nat.sum_divisors_prime_pow (by decide : Nat.Prime 5),Nat.sum_divisors_prime_pow (by decide : Nat.Prime 7)]

private lemma practical_append {m p : ℕ} (hm : Nat.IsPractical m) (hm0 : 0 < m) (hp : 0 < p)
    (hsmall : p ≤ m+1) (a : ℕ) : Nat.IsPractical (m*p^a) := by
  induction a with
  | zero => simpa using hm
  | succ a ih =>
    rw [pow_succ,←mul_assoc]
    apply A373687.practical_mul ih hp
    have hpos := Nat.mul_pos hm0 (pow_pos hp a)
    have hle := Finset.single_le_sum (f:=fun d : ℕ => d) (fun i _ => Nat.zero_le i)
      (Nat.mem_divisors.2 ⟨dvd_rfl,hpos.ne'⟩)
    have := Nat.le_mul_of_pos_right m (pow_pos hp a)
    omega

private lemma row_props (r : Row) (ha : 2 ≤ r.a) (hb : 1 ≤ r.b) (hc : 1 ≤ r.c) :
    Nat.IsPractical r.m ∧ 7 ∣ r.m ∧ r.m ∣ 70^(r.a+r.b+r.c) := by
  have h2 : 4 ≤ 2^r.a := (pow_le_pow_right₀ (by decide : 1 ≤ 2) ha : (2:ℕ)^2 ≤ _)
  have h5 : 5 ≤ 5^r.b := by simpa using (pow_le_pow_right₀ (by decide : 1 ≤ 5) hb : (5:ℕ)^1 ≤ _)
  have htwo : Nat.IsPractical (2^r.a) := by
    simpa using A373687.practical_dyadic (a:=r.a) (t:=1) (by decide)
      (Nat.mul_pos (by decide) (pow_pos (by decide) _))
  have h25 := practical_append htwo (by positivity) (by decide : 0 < 5) (by omega) r.b
  unfold Row.m
  refine ⟨practical_append h25 (by positivity) (by decide) (by nlinarith [Nat.mul_le_mul h2 h5]) r.c,
    dvd_mul_of_dvd_right (dvd_pow_self 7 (by omega : r.c ≠ 0)) _,?_⟩
  rw [pow_add,pow_add]
  exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow_of_dvd (by decide : 2 ∣ 70) _)
    (pow_dvd_pow_of_dvd (by decide : 5 ∣ 70) _)) (pow_dvd_pow_of_dvd (by decide : 7 ∣ 70) _)

private def rows : List Row := [
  ⟨3,5,3⟩,⟨11,4,1⟩,⟨4,1,6⟩,⟨6,5,2⟩,⟨13,2,2⟩,⟨7,1,5⟩,⟨9,5,1⟩,⟨16,2,1⟩,
  ⟨3,4,4⟩,⟨11,3,2⟩,⟨5,2,5⟩,⟨14,3,1⟩,⟨2,7,2⟩,⟨8,2,4⟩,⟨16,1,2⟩,⟨3,3,5⟩]

private def cover (low high : ℕ) : List Row → Bool
  | [] => decide (high ≤ low)
  | r::tail =>
    decide (2 ≤ r.a ∧ 1 ≤ r.b ∧ 1 ≤ r.c ∧ 5*r.m^2+3*r.m ≤ low) &&
      cover (2*r.m*r.divsum) high tail

private lemma cover_sound {low high D n : ℕ} (hD : 1 ≤ D) {R : List Row} (h : cover low high R=true)
    (hl : low*D^2 < 2*n) (hh : 2*n ≤ high*D^2) :
    ∃ r : Row, 2 ≤ r.a ∧ 1 ≤ r.b ∧ 1 ≤ r.c ∧
      5*(r.m*D)^2+3*(r.m*D) < 2*n ∧ n ≤ r.m*D^2*r.divsum := by
  induction R generalizing low with
  | nil =>
    have he : high ≤ low := of_decide_eq_true h
    exact False.elim ((Nat.not_le_of_lt hl) (hh.trans (Nat.mul_le_mul_right _ he)))
  | cons r tail ih =>
    obtain ⟨hhead,hrest⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨ha,hb,hc,hbnd⟩ := of_decide_eq_true hhead
    by_cases hmax : 2*n ≤ 2*r.m*r.divsum*D^2
    · refine ⟨r,ha,hb,hc,?_,by nlinarith only [hmax]⟩
      have h1 := Nat.mul_le_mul_right (D^2) hbnd
      have h2 := Nat.mul_le_mul_left (3*r.m) (by nlinarith [Nat.mul_le_mul_right D hD] : D ≤ D^2)
      nlinarith only [h1,h2,hl]
    · exact ih hrest (by omega)

private def initial := 367653150725000

/-- An explicit dyadic covering by moduli composed only of 2, 5 and 7. -/
theorem adequate {n : ℕ} (hn : 183826575362500 < n) :
    ∃ T : ℕ, 0 < T ∧ (∃ u : ℕ,T ∣ 70^u) ∧ Nat.IsPractical (7*T) ∧
      5*(7*T)^2+3*(7*T) < 2*n ∧ n ≤ (7*T)*sigma (7*T) := by
  let P (j : ℕ) := 2*n ≤ initial*(2^j)^2
  have hex : ∃ j, P j := by
    refine ⟨2*n,?_⟩
    have h := Nat.lt_two_pow_self (n:=2*n)
    dsimp [P,initial]
    nlinarith
  have hj0 : Nat.find hex ≠ 0 := by
    intro he
    have h := Nat.find_spec hex
    rw [he] at h
    simp [P,initial] at h
    omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  have hu := Nat.find_spec hex
  have hl := Nat.find_min hex (by omega : j < Nat.find hex)
  rw [hj] at hu
  simp only [P,pow_succ] at hu
  dsimp [P] at hl
  have hc : cover initial (4*initial) rows=true := by decide +kernel
  obtain ⟨r,ha,hb,hc',hlo,hhi⟩ := cover_sound (D:=2^j) Nat.one_le_two_pow hc
    (by omega : initial*(2^j)^2 < 2*n) (by nlinarith only [hu])
  obtain ⟨hpr,h7,hsmooth⟩ := row_props r ha hb hc'
  obtain ⟨t,ht⟩ := h7
  have hm : 0 < r.m := by unfold Row.m;positivity
  have htpos : 0 < t := by omega
  have hs0 : t ∣ 70^(r.a+r.b+r.c) := (ht ▸ dvd_mul_left t 7).trans hsmooth
  let T := t*2^j
  have he : 7*T=r.m*2^j := by dsimp [T];rw [ht];ring
  refine ⟨T,by dsimp [T];positivity,⟨r.a+r.b+r.c+j,?_⟩,he ▸ practical_doubling hm hpr j,by rwa [he],?_⟩
  · rw [pow_add]
    exact Nat.mul_dvd_mul hs0 (pow_dvd_pow_of_dvd (by decide : 2 ∣ 70) j)
  · rw [he,← divsum_eq] at *
    have hh := Nat.mul_le_mul_left (r.m*2^j) (sigma_scale hm (by positivity : 0 < 2^j))
    nlinarith only [hhi,hh]

end A336431.Seven
