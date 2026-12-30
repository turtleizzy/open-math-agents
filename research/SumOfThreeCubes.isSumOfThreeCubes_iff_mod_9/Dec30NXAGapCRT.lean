import Dec30NXAGapLift

/-! Choosing four parameters simultaneously at all relevant small primes. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne DGap

set_option maxHeartbeats 2000000

namespace AGap

variable {a b c d t u k l m : ℤ} {H : ℕ}

theorem congr (r : a ≡ b [ZMOD m]) (s : c ≡ d [ZMOD m])
    (v : t ≡ u [ZMOD m]) (w : k ≡ l [ZMOD m]) :
    P a c t k ≡ P b d u l [ZMOD m] := by
  have i : L a c ≡ L b d [ZMOD m] := (r.pow 3).add ((s.pow 3).mul_left 4)
  have j : K a c t ≡ K b d u [ZMOD m] :=
    ((v.pow 2).add ((r.mul_left 4).mul s)).mul_left 3
  exact (w.pow 3).mul (i.mul (((i.pow 2).mul_left 16).add (((j.mul v).pow 2).mul_left 3)))

def Class (H : ℕ) (p m : ℤ) : Prop :=
  0 < m ∧ (∀ q : ℕ, q.Prime → 3<q → H<q → ¬(q:ℤ)∣m) ∧
  ∀ y : ℤ, p ≡ y [ZMOD m] → Suitable H y

theorem start : Class 0 (P 1 0 1 47) 288 := by
  obtain ⟨i,_,j,k⟩ := DGap.start
  exact ⟨i,j,fun y v => k y ((show 101 ≡ P 1 0 1 47 [ZMOD (288:ℤ)] by decide).trans v)⟩

theorem Class.next (s : Class H (P a c t k) m) :
    ∃ a c t k m : ℤ, Class (H+1) (P a c t k) m := by
  obtain ⟨pos,exc,g⟩ := s
  by_cases i : (H+1).Prime ∧ 3 < H+1
  · let q := H+1
    have h : q.Prime := i.1
    have j : 3 < q := i.2
    have y := (Nat.prime_iff_prime_int.mp h).coprime_iff_not_dvd.mpr (exc q h j (by omega))
    obtain ⟨v,w⟩ := exists_away h j
    have r : 1-2*(q:ℤ)^2*v ≡ 1 [ZMOD (q:ℤ)] :=
      Int.modEq_iff_dvd.mpr ⟨2*q*v,by ring⟩
    obtain ⟨a',c',t',k',z⟩ := norm_residue h j r
    have u := y.symm.pow_right (n:=3)
    obtain ⟨a'',e1,f1⟩ := Solid.crt u a a'
    obtain ⟨c'',e2,f2⟩ := Solid.crt u c c'
    obtain ⟨t'',e3,f3⟩ := Solid.crt u t t'
    obtain ⟨k'',e4,f4⟩ := Solid.crt u k k'
    refine ⟨a'',c'',t'',k'',m*(q:ℤ)^3,by positivity,?_,?_⟩
    · intro p hp j' l d
      rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd d with e|e
      · exact exc p hp j' (by omega) e
      have f := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow e
      have a := (Nat.prime_dvd_prime_iff_eq hp h).mp (by exact_mod_cast f)
      omega
    intro p u
    obtain ⟨b,d,e⟩ := g p ((congr e1 e2 e3 e4).trans (u.of_dvd (dvd_mul_right _ _)))
    refine ⟨b,d,?_⟩
    intro p' hr w' l
    by_cases b' : p'=q
    · subst p'
      exact ⟨v,w,(z.trans (congr f1 f2 f3 f4)).trans (u.of_dvd (dvd_mul_left _ _))⟩
    exact e p' hr w' (by omega)
  refine ⟨a,c,t,k,m,pos,fun p hp j l => exc p hp j (by omega),?_⟩
  intro p v
  obtain ⟨r,t,u⟩ := g p v
  refine ⟨r,t,?_⟩
  intro q h j l
  have k : q≠H+1 := by intro e;subst q;exact i ⟨h,j⟩
  exact u q h j (by omega)

theorem family (H : ℕ) : ∃ a c t k m : ℤ, Class H (P a c t k) m := by
  induction H with
  | zero => exact ⟨_,_,_,_,_,start⟩
  | succ _ h => obtain ⟨_,_,_,_,_,s⟩ := h;exact s.next

#print axioms family

end AGap

end ThreeCubesResearch.NX
