import Dec27RayLift

/-! Square sums supported at two fixed primes, with the sum of all three
coordinates prescribed independently at other primes. -/
namespace ThreeCubesResearch.RayConic
open ID GUCone.Approx

variable {n : ℤ} {p l m : ℕ}

theorem base_square (hp : RootBase n p) : RootBase n (p^2) := by
  intro i
  simpa only [Nat.cast_pow,pow_mul] using hp (2*i)

theorem make_pair (n : ℤ) (hn : n ≠ 0) (m : ℕ) (hm : 0 < m) :
    ∃ p l : ℕ, Bases p l ∧ p.Prime ∧ l.Prime ∧ p%3=2 ∧ l%3=2 ∧ RootBase n p ∧ RootBase n l ∧
      m.Coprime (p*l) ∧ IsCoprime ((p:ℤ)*l) (2*n) := by
  have he (B : ℕ) : ∃ p : ℕ, B<p ∧ m.Coprime p ∧ IsCoprime (p:ℤ) (2*n) ∧
      p.Prime ∧ p%3=2 ∧ RootBase n p := by
    obtain ⟨t,ht,hp,h3⟩ := Nat.forall_exists_prime_gt_and_modEq
      (max B (max m (2*n).natAbs)) (a:=2) (q:=3) (by decide) (by decide)
    have hnt : ¬ (t:ℤ) ∣ 2*n := by
      intro hd
      have := Int.natAbs_dvd_natAbs.mpr hd
      rw [Int.natAbs_natCast] at this
      exact Nat.not_dvd_of_pos_of_lt
        (Int.natAbs_pos.mpr (mul_ne_zero (by decide) hn)) (by omega) this
    have hm' := (hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hm (by omega : m<t))).symm
    have hc := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hnt
    exact ⟨t,by omega,hm',hc,hp,by unfold Nat.ModEq at h3;omega,RootBase.of_inert hp (by unfold Nat.ModEq at h3;omega)
      (fun h => hnt (dvd_mul_of_dvd_right h _))⟩
  obtain ⟨p,_,a,b,c,r,e⟩ := he 1
  obtain ⟨l,hpl,a',b',c',r',e'⟩ := he p
  exact ⟨p,l,⟨c.one_lt,c'.one_lt,(Nat.coprime_primes c c').mpr hpl.ne⟩,
    c,c',r,r',e,e',a.mul_right a',b.mul_left b'⟩

theorem smooth (hp : RootBase n p) (hl : RootBase n l) (hn : ¬ ∃ y : ℤ, y^3=n)
    (hb : Bases p l) (hm : 0<m) (hc : m.Coprime (p*l)) (b K : ℤ)
    {u v : ℝ} (hu : u<v) :
    ∃ q S : ℤ, K < q ∧ (p:ℤ)*l ∣ q ∧ (∃ k : ℕ, q ∣ ((p:ℤ)*l)^k) ∧
      q^2 ≡ 1 [ZMOD (m:ℤ)] ∧ S ≡ b [ZMOD (m:ℤ)] ∧
      (p:ℤ)*l*q^2 ∣ n-S^3 ∧ u < (S:ℝ)/q^2 ∧ (S:ℝ)/q^2 < v := by
  have hc' : m.Coprime (p^2*l^2) := by rw [←mul_pow];exact hc.pow_right _
  obtain ⟨i,j,hi,hj,hmod,S,hs,he,h1,h2⟩ :=
    (base_square hp).smooth (base_square hl) hn (hb.pow (by decide)) hm hc' b
      1 (K.natAbs+1) hu
  have pp : 1<p := hb.pgt
  have pl : 1<l := hb.qgt
  have hki : K.natAbs < p^i :=
    lt_of_le_of_lt (by omega : K.natAbs ≤ i)
      ((Nat.lt_two_pow_self (n:=i)).trans_le (Nat.pow_le_pow_left pp i))
  have hkl : K.natAbs < p^i*l^j :=
    hki.trans_le (Nat.le_mul_of_pos_right _ (pow_pos (by omega) j))
  refine ⟨(p:ℤ)^i*l^j,S,?_,?_,?_,?_,hs,?_,?_,?_⟩
  · have he' : |K| < (p:ℤ)^i*l^j := by
      rw [←Int.natCast_natAbs]
      exact_mod_cast hkl
    exact (le_abs_self K).trans_lt he'
  · exact mul_dvd_mul (dvd_pow_self _ (by omega : i≠0)) (dvd_pow_self _ (by omega : j≠0))
  · refine ⟨i+j,?_⟩
    rw [mul_pow]
    exact mul_dvd_mul (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega))
  · have h := Int.natCast_modEq_iff.mpr hmod
    push_cast at h
    simpa only [mul_pow,←pow_mul,mul_comm 2 i,mul_comm 2 j] using h
  · have hm' := he.dvd
    push_cast at hm'
    refine dvd_trans ?_ hm'
    refine ⟨(p:ℤ)*l,?_⟩
    rw [pow_one,←pow_mul,←pow_mul,mul_comm 2 i,mul_comm 2 j,pow_mul,pow_mul]
    ring
  · push_cast
    push_cast at h1
    simpa only [mul_pow,←pow_mul,mul_comm 2 i,mul_comm 2 j] using h1
  · push_cast
    push_cast at h2
    simpa only [mul_pow,←pow_mul,mul_comm 2 i,mul_comm 2 j] using h2

#print axioms smooth
#print axioms make_pair
end ThreeCubesResearch.RayConic
