import Dec27CRChordSeven

/-! A signed specialization and a local choice at every prime. -/
namespace ThreeCubesResearch.CubicReturn.Chord
open CubeFactor

variable {n s u h a b c : ℤ} {p k : ℕ}

theorem orient (ha : n%9≠4) (hb : n%9≠5) :
    ∃ e : ℤ, (e=1 ∨ e= -1) ∧ Good9 (↑(e*n+1)) := by
  have tbl : ∀ z : ZMod 9, z≠4 → z≠5 → Good9 (z+1) ∨ Good9 (-z+1) := by decide
  have h4 : (n:ZMod 9)≠4 := fun e => ha (by
    have := (ZMod.intCast_eq_intCast_iff n 4 9).mp (by simpa using e)
    unfold Int.ModEq at this
    omega)
  have h5 : (n:ZMod 9)≠5 := fun e => hb (by
    have := (ZMod.intCast_eq_intCast_iff n 5 9).mp (by simpa using e)
    unfold Int.ModEq at this
    omega)
  rcases tbl n h4 h5 with e|e
  · exact ⟨1,.inl rfl,by simpa using e⟩
  · exact ⟨-1,.inr rfl,by simpa using e⟩

theorem binary (h₉ : Good9 (↑(n+1))) (hp : p.Prime) (h₇ : p≠7) (k : ℕ) :
    ∃ x y : ℤ, x^3+y^3 ≡ n+1 [ZMOD (p:ℤ)^k] := by
  have cp : IsCoprime (p:ℤ) 7 := by
    change IsCoprime (p:ℤ) ((7:ℕ):ℤ)
    exact (hp.coprime_iff_not_dvd.mpr
      (fun d => h₇ ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp d))).isCoprime
  have cp₀ : IsCoprime (9:ℤ) 7 := ⟨-3,4,by decide⟩
  obtain ⟨r,er,er₇⟩ := NormLift.crt
    (show IsCoprime (9*(p:ℤ)^k) 7 from cp₀.mul_left cp.pow_left) (n+1) 1
  have g9 : Good9 (r:ZMod 9) := by
    rw [(ZMod.intCast_eq_intCast_iff ..).mpr (er.symm.of_dvd (dvd_mul_right 9 _))]
    exact h₉
  have g7 : Good7 (r:ZMod 7) := by
    rw [(ZMod.intCast_eq_intCast_iff ..).mpr er₇.symm]
    decide
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,y,e⟩ := local_pair g9 g7 p
  let f : ℤ_[p] →+* ZMod (p^k) := PadicInt.toZModPow k
  refine ⟨(f x).val,(f y).val,Int.ModEq.trans ?_ (er.symm.of_dvd (dvd_mul_left _ 9))⟩
  rw [←Nat.cast_pow,←ZMod.intCast_eq_intCast_iff]
  push_cast
  rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  simpa using congrArg f e

structure Seed (n : ℤ) (p k : ℕ) (s u h : ℤ) : Prop where
  hit : value s u h ≡ 4*n [ZMOD (p:ℤ)^(k+1)]
  par : p=2 → Even (s+gap s u h)
  unit : ¬ (p:ℤ)∣mark s u h

theorem seed (h₉ : Good9 (↑(n+1))) (hp : p.Prime) (k : ℕ) :
    ∃ s u h : ℤ, Seed n p k s u h := by
  by_cases eq : p=7
  · subst p
    obtain ⟨s,h,hv,hm⟩ := seven n k
    exact ⟨s,1,h,by simpa using hv,by intro h;omega,by simpa using hm⟩
  obtain ⟨x,y,e⟩ := binary h₉ hp eq (k+1)
  refine ⟨x+y,0,y-x,?_,?_,?_⟩
  · rw [show value (x+y) 0 (y-x)=4*(x^3+y^3)-4 by unfold value mark gap center;ring]
    convert (e.mul_left 4).sub_right 4 using 1
    ring
  · exact fun _ => ⟨x,by unfold gap center;ring⟩
  · simpa [mark,center] using
      (show ¬(p:ℤ)∣1 from fun d => (Nat.prime_iff_prime_int.mp hp).not_isUnit (isUnit_of_dvd_one d))

theorem Seed.move (g : Seed n p k s u h)
    (hs : a ≡ s [ZMOD (p:ℤ)^(k+1)]) (hu : b ≡ u [ZMOD (p:ℤ)^(k+1)])
    (hh : c ≡ h [ZMOD (p:ℤ)^(k+1)]) : Seed n p k a b c := by
  obtain ⟨e,ed,em⟩ := congr hs hu hh
  refine ⟨e.trans g.hit,?_,fun d => g.unit
    ((em.of_dvd (dvd_pow_self _ (by omega))).dvd_iff.mp d)⟩
  rintro rfl
  have eq := (hs.add ed).of_dvd (dvd_pow_self ((2:ℕ):ℤ) (by omega : k+1≠0))
  exact even_iff_two_dvd.mpr (eq.dvd_iff.mpr (even_iff_two_dvd.mp (g.par rfl)))

#print axioms orient
#print axioms binary
#print axioms seed
#print axioms Seed.move

end ThreeCubesResearch.CubicReturn.Chord
