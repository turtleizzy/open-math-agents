import UniformScaleChoice

namespace ThreeCubesResearch.UniformAssembly
open CubicPath UniformEndpoints UniformRichmond UniformPrimeProgressions UniformProjection
open TangentLifts UniformFiberBezout

structure PrimeAt (n e f z : ℤ) (Q Y : Point ℤ) (g M T p : ℕ) : Prop where
  first : (p:ℤ)∣f → ¬p∣T
  second : (p:ℤ)∣z → p∣T
  leftD : ¬p∣T → ¬(p:ℤ)∣Q 3
  rightD : p∣T → ¬(p:ℤ)∣Y 3
  leftN : (p:ℤ)∣n → ¬p∣T → ∃ i : Fin 3, ¬(p:ℤ)∣Q i.castSucc
  rightN : (p:ℤ)∣n → p∣T → ∃ i : Fin 3, ¬(p:ℤ)∣Y i.castSucc
  leftV : p∣6*M → ¬p∣T → Admits n Q g (z*e) (if p=3 then g*9 else p)
  rightV : p∣6*M → p∣T → Admits n Y g (f*e) (if p=3 then g*9 else p)

theorem primes {n e : ℤ} (D : SeedData n e) (M : ℕ) (s : ℤ) (h9 : (s:ZMod 9)=D.atNine)
    (loc : ∀ p : ℕ, p.Prime → p≠3 → p∣control D M → Good D M p s)
    (p : ℕ) (hp : p.Prime) :
    PrimeAt n e (firstFactor D.j D.a D.d D.k s) (secondFactor D.b s) (X D.j D.l D.d D.k s)
      D.Y D.g M (badSupport D.special D.k s) p := by
  by_cases h3 : p=3
  · subst p
    rcases D.three s h9 with ⟨yes,hf,hd,hn,hv⟩|⟨no,hz,hd,hn,hv⟩
    · exact ⟨fun h => (hf h).elim,fun _ => yes,fun h => (h yes).elim,fun _ => hd,
        fun _ h => (h yes).elim,fun _ _ => hn,fun _ h => (h yes).elim,fun _ _ => by simpa using hv⟩
    · exact ⟨fun _ => no,fun h => (hz h).elim,fun _ => hd,fun h => (no h).elim,
        fun _ _ => hn,fun _ h => (no h).elim,fun _ _ => by simpa using hv,fun _ h => (no h).elim⟩
  letI : Fact p.Prime := ⟨hp⟩
  let φ := Int.castRingHom (ZMod p)
  have red (x : ℤ) : (x:ZMod p)=0 ↔ (p:ℤ)∣x := ZMod.intCast_zmod_eq_zero_iff_dvd x p
  have aw := D.away p hp h3
  have dl := mt (red D.d).1 aw.1
  have bl := mt (red D.b).1 aw.2.1
  have ll := mt (red D.l).1 aw.2.2
  have bad := support_iff h3 D.k s D.special
  change p∣badSupport D.special D.k s ↔ _ at bad
  have excluded (h : p∣control D M) : ¬p∣badSupport D.special D.k s := by
    intro hT
    have z := loc p hp h3 h
    exact (bad.1 hT).elim z.1 z.2.1
  have nq (hT : p∣badSupport D.special D.k s) : ¬(p:ℤ)∣D.k :=
    fun h => excluded (control_dvd D M p (Or.inr (Or.inl h))) hT
  have kn (hn : (p:ℤ)∣n) : (D.k:ZMod p)=0 := by
    have id := congrArg φ D.identity
    have n0 := (red n).2 hn
    have u3 : (3:ZMod p)≠0 := fun h => h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 ((CharP.cast_eq_zero_iff _ p 3).1 h))
    have u9 : (9:ZMod p)≠0 := by convert pow_ne_zero 2 u3 using 1 <;> norm_num
    have hz : (9:ZMod p)*(D.k:ZMod p)=0 := by simpa [φ,n0] using id.symm
    exact (mul_eq_zero.mp hz).resolve_left u9
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro hf hT
    have af : (D.a:ZMod p)≠0 := fun h => excluded (control_dvd D M p (Or.inr (Or.inr (Or.inr ((red _).1 h))))) hT
    have kf := mt (red _).1 (nq hT)
    have q3 : (3:ZMod p)≠0 := fun h => h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 ((CharP.cast_eq_zero_iff _ p 3).1 h))
    have hpair := degenerate_pair (d:=(D.d:ZMod p)) q3 (Or.inl kf) (bad.1 hT)
      (omitZero D.j) (axis D.j) (UniformEndpoints.distinct D.j)
    have z := (red _).2 hf
    change φ (firstFactor D.j D.a D.d D.k s)=0 at z
    erw [map_factor] at z
    exact (mul_ne_zero af hpair) z
  · intro h
    have z := (red _).2 h
    change ((D.b*s^18:ℤ):ZMod p)=0 at z
    push_cast at z
    exact bad.2 (Or.inl (by by_contra hs; exact pow_ne_zero 18 hs ((mul_eq_zero.1 z).resolve_left bl)))
  · intro hT dv
    have uu := not_or.mp (mt bad.2 hT)
    have z := (red _).2 dv
    rw [XD] at z
    push_cast [H] at z
    exact (mul_ne_zero ll (mul_ne_zero (mul_ne_zero dl (pow_ne_zero 2 uu.1)) uu.2)) z
  · exact fun hT dv => excluded (control_dvd D M p (Or.inr (Or.inr (Or.inl dv)))) hT
  · intro hn hT
    have uu := not_or.mp (mt bad.2 hT)
    obtain ⟨i,hi⟩ := nonzero_numerator (d:=(D.d:ZMod p)) (kn hn) uu.1 ll (omitZero D.j) (axis D.j)
    refine ⟨i,fun dv => hi ?_⟩
    have z := (red _).2 dv
    have eq := congrFun (map_X φ D.j D.l D.d D.k s) i.castSucc
    exact eq.symm.trans z
  · exact fun hn hT => (nq hT ((red _).1 (kn hn))).elim
  · intro h _
    have v := (loc p hp h3 (control_dvd D M p (Or.inl h))).2.2 h
    rw [if_neg h3,admitted]
    have eq : reduce p (X D.j D.l D.d D.k s)=X D.j (D.l:ZMod p) (D.d:ZMod p) (D.k:ZMod p) (s:ZMod p) := map_X φ ..
    rw [eq]
    convert v using 1 <;> simp [secondFactor] <;> ring
  · exact fun hm hT => (excluded (control_dvd D M p (Or.inl hm)) hT).elim

#print axioms primes
end ThreeCubesResearch.UniformAssembly
