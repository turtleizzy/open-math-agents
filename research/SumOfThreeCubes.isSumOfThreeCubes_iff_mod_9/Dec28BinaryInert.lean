import Dec28BinaryJoin

/-! Two distinct signed primes with enough freedom for the two cube lifts. -/
namespace ThreeCubesResearch.BinaryRoot

variable {m n q b a : ℤ}

structure Inert (n a : ℤ) : Prop where
  prime : Prime a
  residue : a.natAbs%3=2
  away : ¬a∣n

theorem Inert.cube (h : Inert n a) {N : ℤ} (d : a ∣ n-N) (k : ℕ) (hk : 0<k) :
    ∃ t : ℤ, N ≡ t^3 [ZMOD a^k] := by
  let p := a.natAbs
  let _ : Fact p.Prime := ⟨Int.prime_iff_natAbs_prime.mp h.prime⟩
  have he : (N:ZMod p)≠0 := by
    intro hx
    have de := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hx
    change (a.natAbs:ℤ)∣N at de
    rw [Int.natCast_natAbs,abs_dvd] at de
    exact h.away (by simpa using dvd_add d de)
  obtain ⟨t,v,ht,_⟩ := CubicReturn.Greedy.lift (p:=p) h.residue (a:=1)
    (by simp) he hk (M:=1) (by decide) 0
  rw [one_mul] at ht
  refine ⟨t,Int.ModEq.symm (Int.modEq_iff_dvd.mpr ?_)⟩
  have hd : a∣(p:ℤ) := by simp [p,dvd_abs]
  exact dvd_trans (pow_dvd_pow_of_dvd hd k) ⟨v,by linear_combination ht⟩

theorem choose (hn : n≠0) (hm : m≠0) (hc : IsCoprime (9*m) a) (P : ℕ) :
    ∃ b, Inert n b ∧ P<b.natAbs ∧ b ≡ a [ZMOD 9*m] := by
  have hp : 0<3*m.natAbs := by omega
  have c : IsCoprime a (3*((3*m.natAbs:ℕ):ℤ)) := by
    have d : 3*((3*m.natAbs:ℕ):ℤ) ∣ 9*m := by
      push_cast
      rw [←mul_assoc,show (3:ℤ)*3=9 by decide]
      exact mul_dvd_mul_left _ ((abs_dvd ..).mpr (dvd_refl _))
    exact hc.symm.of_isCoprime_of_dvd_right d
  obtain ⟨p,s,hl,pr,hi,hs,e⟩ := Spin.inert_progression hp c (P+n.natAbs)
  have ee : s*p ≡ a [ZMOD 9*m] := by
    apply e.of_dvd
    push_cast
    rw [←mul_assoc,show (3:ℤ)*3=9 by decide]
    exact mul_dvd_mul_left _ ((dvd_abs ..).mpr (dvd_refl _))
  have hh : (s*p).natAbs=p := by rcases hs with rfl|rfl <;> simp
  have hpr : Prime (s*(p:ℤ)) := Int.prime_iff_natAbs_prime.mpr (by rwa [hh])
  have hd : ¬ (s*(p:ℤ)) ∣ n := by
    intro d
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natAbs_dvd_natAbs.mpr d)
    omega
  exact ⟨s*p,⟨hpr,by rwa [hh],hd⟩,by omega,ee⟩

structure Liftable (n a : ℤ) : Prop where
  ne : a≠0
  cube : ∀ {N : ℤ}, a ∣ n-N → ∀ k : ℕ, 0<k → ∃ t : ℤ, N ≡ t^3 [ZMOD a^k]

structure Two (n m b q : ℤ) : Prop where
  ib : Inert n b
  iq : Liftable n q
  cb : IsCoprime (9*m) b
  cq : IsCoprime (9*m) q
  cp : IsCoprime b q
  at_m : q ≡ 1 [ZMOD 9*m]
  at_b : q ≡ 1 [ZMOD b]

theorem choose_q (hn : n≠0) (hm : m≠0) (ib : Inert n b)
    (cb : IsCoprime (9*m) b) (P : ℕ) :
    ∃ q, Two n m b q ∧ P<q.natAbs := by
  obtain ⟨q,iq,hp,hq⟩ := choose hn (mul_ne_zero hm ib.prime.ne_zero)
    (isCoprime_one_right (x:=9*(m*b))) P
  rw [←mul_assoc] at hq
  have am := hq.of_dvd (dvd_mul_right (9*m) b)
  have ab := hq.of_dvd (dvd_mul_left b (9*m))
  exact ⟨q,⟨ib,⟨iq.prime.ne_zero,iq.cube⟩,cb,Spin.coprime_transfer am isCoprime_one_right,
    Spin.coprime_transfer ab isCoprime_one_right,am,ab⟩,hp⟩

end ThreeCubesResearch.BinaryRoot
