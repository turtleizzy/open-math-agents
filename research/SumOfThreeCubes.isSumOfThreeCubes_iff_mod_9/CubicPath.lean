import FormalConjectures.Wikipedia.SumOfThreeCubes

/-! Secants on the projective cubic surface and specialization of rational
curves with prescribed denominator conditions at finitely many primes. -/

namespace ThreeCubesResearch.CubicPath

open Polynomial SumOfThreeCubes

abbrev Point (R : Type*) := Fin 4 → R

def On {R : Type*} [CommRing R] (n : R) (P : Point R) : Prop :=
  P 0^3 + P 1^3 + P 2^3 = n * P 3^3

def scale {R : Type*} [Mul R] (a : R) (P : Point R) : Point R := fun i => a*P i

def infinity {R : Type*} [CommRing R] (a : R) : Point R := ![a,-a,0,0]

def swap {R : Type*} (P : Point R) : Point R := ![P 1,P 0,P 2,P 3]

def mix {R : Type*} [CommRing R] (n : R) (P Q : Point R) :=
  P 0^2*Q 0 + P 1^2*Q 1 + P 2^2*Q 2 - n*P 3^2*Q 3

def chord {R : Type*} [CommRing R] (n : R) (P Q : Point R) : Point R :=
  fun i => mix n Q P*P i - mix n P Q*Q i

theorem chord_on {R : Type*} [CommRing R] {n : R} {P Q : Point R}
    (hp : On n P) (hq : On n Q) : On n (chord n P Q) := by
  set u := mix n Q P with hu
  set v := mix n P Q with hv
  have h : u*mix n P Q - v*mix n Q P = 0 := by rw [← hu,← hv]; ring
  unfold On at hp hq ⊢
  simp only [chord,← hu,← hv]
  unfold mix at h
  linear_combination u^3*hp-v^3*hq-3*u*v*h

theorem chord_infinity_left {R : Type*} [CommRing R] (n a : R) (Q : Point R) :
    chord n (infinity a) Q = scale (-a^2*(Q 0+Q 1)) (swap Q) := by
  funext i
  fin_cases i <;> simp [chord,infinity,mix,scale,swap] <;> ring

theorem chord_infinity_right {R : Type*} [CommRing R] (n a : R) (P : Point R) :
    chord n P (infinity a) = scale (a^2*(P 0+P 1)) (swap P) := by
  funext i
  fin_cases i <;> simp [chord,infinity,mix,scale,swap] <;> ring

def atParam (F : Point ℤ[X]) (t : ℤ) : Point ℤ := fun i => (F i).eval t

theorem eval_chord (n : ℤ) (P Q : Point ℤ[X]) (t : ℤ) :
    atParam (chord (C n) P Q) t = chord n (atParam P t) (atParam Q t) := by
  ext i
  simp [chord,mix,atParam]

theorem split_three {d : ℤ} (hd : d ≠ 0) : ∃ k : ℕ, ∃ u : ℤ, ¬3 ∣ u ∧ d=3^k*u := by
  obtain ⟨a,ha|ha⟩ := Int.eq_nat_or_neg d <;> subst d
  · obtain ⟨k,u,hu,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show a ≠ 0 by omega) 3 (by decide)
    exact ⟨k,u,by exact_mod_cast hu,by exact_mod_cast he⟩
  · obtain ⟨k,u,hu,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show a ≠ 0 by omega) 3 (by decide)
    exact ⟨k,-(u:ℤ),by rw [Int.dvd_neg]; exact_mod_cast hu,by rw [he]; push_cast; ring⟩

private theorem local_value {m d u v t s : ℤ} (hd : d ≠ 0)
    (f : ℤ[X]) (hs : f.eval s = d*u) (ht : m*d ∣ t-s)
    (hv : f.eval t = d*v) : u ≡ v [ZMOD m] := by
  have h := ht.trans (sub_dvd_eval_sub t s f)
  obtain ⟨b,hb⟩ := h
  rw [hv,hs] at hb
  apply Int.modEq_of_dvd
  refine ⟨b,?_⟩
  apply mul_left_cancel₀ hd
  linear_combination hb

private theorem coprime_congr {m u v : ℤ} (h : u ≡ v [ZMOD m]) (hu : IsCoprime m u) :
    IsCoprime m v := by
  obtain ⟨z,hz⟩ := h.dvd
  obtain ⟨a,b,hab⟩ := hu
  exact ⟨a-b*z,b,by linear_combination hab+b*hz⟩

/-- Glue an endpoint whose denominator is coprime to m to a second endpoint
whose denominator is coprime to three. Both endpoint vectors may have
arbitrary nonzero projective scale factors. -/
theorem join_endpoints {n m a b : ℤ} (F : Point ℤ[X]) (P Q : Point ℤ)
    (hF : ∀ t, On n (atParam F t)) (h0 : atParam F 0 = scale a P)
    (h1 : atParam F 1 = scale b Q) (ha : a≠0) (hb : b≠0)
    (hm : IsCoprime 3 m) (hP : IsCoprime m (P 3)) (hQ : ¬3 ∣ Q 3) :
    ∃ D : ℤ, IsCoprime (3*m) D ∧ IsSumOfThreeCubes (D^3*n) := by
  obtain ⟨j,u,hu,he⟩ := split_three ha
  obtain ⟨k,v,hv,hf⟩ := split_three hb
  have hU : u≠0 := by intro h; simp [he,h] at ha
  let w : ℤ := 3^k
  have hw : w≠0 := pow_ne_zero _ (by decide)
  have p3 : Prime (3:ℤ) := by norm_num
  have h3u := p3.coprime_iff_not_dvd.2 hu
  have hwu : IsCoprime u w := h3u.symm.pow_right
  have hcrt : IsCoprime (m*u) (3*w) :=
    (hm.symm.mul_left h3u.symm).mul_right ((hm.symm.mul_left h3u.symm).pow_right)
  obtain ⟨c,e,hce⟩ := hcrt
  let t := (m*u)*c
  have ht0 : m*u ∣ t-0 := ⟨c,by simp [t]⟩
  have ht1 : 3*w ∣ t-1 := ⟨-e,by dsimp [t,w] at *; linear_combination hce⟩
  have hx0 (i) : (F i).eval 0 = u*(3^j*P i) := by
    have h := congrFun h0 i
    simpa [atParam,scale,he,mul_assoc,mul_left_comm,mul_comm] using h
  have hx1 (i) : (F i).eval 1 = w*(v*Q i) := by
    simpa [atParam,scale,w,hf,mul_assoc] using congrFun h1 i
  have hdiv (i : Fin 4) : u*w ∣ (F i).eval t := by
    apply hwu.mul_dvd
    · have h := (dvd_mul_left u m).trans (ht0.trans (sub_dvd_eval_sub t 0 (F i)))
      exact (dvd_sub_left (hx0 i ▸ dvd_mul_right _ _)).mp h
    · have h := (dvd_mul_left w 3).trans (ht1.trans (sub_dvd_eval_sub t 1 (F i)))
      exact (dvd_sub_left (hx1 i ▸ dvd_mul_right _ _)).mp h
  choose G hG using hdiv
  have hmg : IsCoprime m (w*G 3) := by
    apply coprime_congr (local_value hU (F 3) (hx0 3) ht0 (by rw [hG 3]; ring))
    exact hm.symm.pow_right.mul_right hP
  have h3g : IsCoprime 3 (u*G 3) := by
    apply coprime_congr (local_value hw (F 3) (hx1 3) ht1 (by rw [hG 3]; ring))
    exact (p3.coprime_iff_not_dvd.2 hv).mul_right (p3.coprime_iff_not_dvd.2 hQ)
  refine ⟨G 3,h3g.of_mul_right_right.mul_left hmg.of_mul_right_right,G 0,G 1,G 2,?_⟩
  have h := hF t
  unfold On at h
  simp only [atParam,hG] at h
  apply mul_left_cancel₀ (pow_ne_zero 3 (mul_ne_zero hU hw))
  linear_combination -h

/-- A polynomial family through a point at infinity and a rational point
whose displayed denominator is coprime to m. -/
def OnPath (n m : ℤ) (F : Point ℤ[X]) : Prop :=
  ∃ (P : Point ℤ) (e a : ℤ), e≠0 ∧ a≠0 ∧
    (∀ t, On n (atParam F t)) ∧ atParam F 0 = infinity e ∧
    atParam F 1 = scale a P ∧ IsCoprime m (P 3) ∧ P 3 ≠ 0

def Accessible (n m : ℤ) : Prop := ∃ F, OnPath n m F

private theorem unscale_on {n a : ℤ} {P : Point ℤ} (ha : a ≠ 0)
    (h : On n (scale a P)) : On n P := by
  unfold On scale at *
  apply mul_left_cancel₀ (pow_ne_zero 3 ha)
  linear_combination h

theorem pair_nonzero {n : ℤ} {P : Point ℤ} (hn : ¬∃ z : ℤ, n=z^3)
    (hD : P 3 ≠ 0) (hP : On n P) : P 0+P 1 ≠ 0 := by
  intro he
  have h1 : P 1 = -P 0 := by omega
  unfold On at hP
  rw [h1] at hP
  have h : P 2^3 = P 3^3*n := by linear_combination hP
  have hd3 : P 3^3 ∣ P 2^3 := ⟨n,h⟩
  have hd := Int.natAbs_dvd_natAbs.mpr hd3
  simp only [Int.natAbs_pow] at hd
  have hz := Int.natAbs_dvd_natAbs.mp ((Nat.pow_dvd_pow_iff (by decide : 3≠0)).1 hd)
  obtain ⟨z,hz⟩ := hz
  apply hn
  refine ⟨z,?_⟩
  rw [hz,mul_pow] at h
  exact (mul_left_cancel₀ (pow_ne_zero 3 hD) h).symm

private theorem swap_scale (a : ℤ) (P : Point ℤ) : swap (scale a P) = scale a (swap P) := by
  funext i; fin_cases i <;> rfl

private theorem scale_scale (a b : ℤ) (P : Point ℤ) : scale a (scale b P) = scale (a*b) P := by
  funext i; simp [scale,mul_assoc]

/-- Endpoint secants have nonzero scale when the target is not a cube. -/
theorem chord_endpoints {n e a f b : ℤ} (A B : Point ℤ[X]) (P Q : Point ℤ)
    (hn : ¬∃ z : ℤ, n=z^3) (he : e≠0) (ha : a≠0) (hf : f≠0) (hb : b≠0)
    (hA : ∀ t, On n (atParam A t)) (A0 : atParam A 0=infinity e)
    (A1 : atParam A 1=scale a P) (hPd : P 3≠0)
    (hB : ∀ t, On n (atParam B t)) (B0 : atParam B 0=infinity f)
    (B1 : atParam B 1=scale b Q) (hQd : Q 3≠0) :
    ∃ c d : ℤ, c≠0 ∧ d≠0 ∧ chord n (atParam A 0) (atParam B 1)=scale c (swap Q) ∧
      chord n (atParam A 1) (atParam B 0)=scale d (swap P) := by
  have hP' := unscale_on ha (A1 ▸ hA 1)
  have hQ' := unscale_on hb (B1 ▸ hB 1)
  have eP := pair_nonzero hn hPd hP'
  have eQ := pair_nonzero hn hQd hQ'
  let c := -e^2*((scale b Q) 0+(scale b Q) 1)*b
  let d := f^2*((scale a P) 0+(scale a P) 1)*a
  have h0 : chord n (atParam A 0) (atParam B 1)=scale c (swap Q) := by
    dsimp only [c]; rw [A0,B1,chord_infinity_left,swap_scale,scale_scale]
  have h1 : chord n (atParam A 1) (atParam B 0)=scale d (swap P) := by
    dsimp only [d]; rw [A1,B0,chord_infinity_right,swap_scale,scale_scale]
  have hc : c ≠ 0 := by
    dsimp only [c,scale]; rw [← mul_add]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ he)) (mul_ne_zero hb eQ)) hb
  have hd : d ≠ 0 := by dsimp only [d,scale]; rw [← mul_add]; positivity
  exact ⟨c,d,hc,hd,h0,h1⟩

/-- Connect two accessible affine endpoints by a single polynomial secant family.
The endpoints of the new family are the coordinate swaps of the originals. -/
theorem connect_paths {n e a f b : ℤ} (A B : Point ℤ[X]) (P Q : Point ℤ)
    (hn : ¬∃ z : ℤ, n=z^3) (he : e≠0) (ha : a≠0) (hf : f≠0) (hb : b≠0)
    (hA : ∀ t, On n (atParam A t)) (A0 : atParam A 0=infinity e)
    (A1 : atParam A 1=scale a P) (hPd : P 3≠0)
    (hB : ∀ t, On n (atParam B t)) (B0 : atParam B 0=infinity f)
    (B1 : atParam B 1=scale b Q) (hQd : Q 3≠0) :
    ∃ (F : Point ℤ[X]) (c d : ℤ), c≠0 ∧ d≠0 ∧ (∀ t, On n (atParam F t)) ∧
      atParam F 0=scale c (swap Q) ∧ atParam F 1=scale d (swap P) := by
  let R : Point ℤ[X] := fun i => (B i).comp (1-X)
  have hR (t : ℤ) : atParam R t = atParam B (1-t) := by
    funext i; simp [atParam,R,eval_comp]
  let F := chord (C n) A R
  have hF (t : ℤ) : On n (atParam F t) := by
    dsimp only [F]; rw [eval_chord,hR]; exact chord_on (hA _) (hB _)
  obtain ⟨c,d,hc,hd,h0,h1⟩ := chord_endpoints A B P Q hn he ha hf hb hA A0 A1 hPd hB B0 B1 hQd
  refine ⟨F,c,d,hc,hd,hF,?_,?_⟩
  · simpa only [F,eval_chord,hR,sub_zero] using h0
  · simpa only [F,eval_chord,hR,sub_self] using h1

/-- Joining the two polynomial families by secants preserves the desired
denominator separately near the endpoints. -/
theorem combine {n m : ℤ} (hm : IsCoprime 3 m) (hA : Accessible n 3) (hB : Accessible n m) :
    ∃ D : ℤ, IsCoprime (3*m) D ∧ IsSumOfThreeCubes (D^3*n) := by
  by_cases hn : ∃ z : ℤ, n=z^3
  · obtain ⟨z,rfl⟩ := hn
    exact ⟨1,isCoprime_one_right,z,0,0,by ring⟩
  obtain ⟨A,P,e,a,he,ha,hA,A0,A1,hP,hPd⟩ := hA
  obtain ⟨B,Q,f,b,hf,hb,hB,B0,B1,hQ,hQd⟩ := hB
  obtain ⟨F,c,d,hc,hd,hF,h0,h1⟩ := connect_paths A B P Q hn he ha hf hb hA A0 A1 hPd hB B0 B1 hQd
  exact join_endpoints F (swap Q) (swap P) hF h0 h1 hc hd hm hQ
    ((show Prime (3:ℤ) by norm_num).coprime_iff_not_dvd.1 hP)

end ThreeCubesResearch.CubicPath
