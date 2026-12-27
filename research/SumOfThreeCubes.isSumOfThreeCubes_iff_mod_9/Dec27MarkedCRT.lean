import Dec27MarkedLocal

/-! Simultaneous seeds at arbitrary moduli. -/
namespace ThreeCubesResearch.MarkedShift
open GUCone.Approx

variable {n m p : ℤ}

private theorem paste {a b : ℤ} (h : IsCoprime m p) (ha : a ≡ b [ZMOD m])
    (hb : a ≡ b [ZMOD p]) : a ≡ b [ZMOD m*p] :=
  Int.modEq_iff_dvd.mpr (h.mul_dvd ha.dvd hb.dvd)

theorem loc_mul (h : IsCoprime m p) (hm : Loc n m) (hp : Loc n p) :
    Loc n (m*p) := by
  obtain ⟨g,t,c,a,hg,ht,ha,i,hi⟩ := hm
  obtain ⟨G,T,C,A,hG,hT,hA,I,hI⟩ := hp
  obtain ⟨u,ug,uG⟩ := crt h g G
  obtain ⟨v,vt,vT⟩ := crt h t T
  obtain ⟨w,wc,wC⟩ := crt h c C
  obtain ⟨s,sa,sA⟩ := crt h a A
  obtain ⟨r,ri,rI⟩ := crt h i I
  refine ⟨u,v,w,s,(coprime_mod ug hg).mul_left (coprime_mod uG hG),paste h ?_ ?_,paste h ?_ ?_,
    r,paste h ((ri.mul vt).trans hi) ((rI.mul vT).trans hI)⟩
  · exact ht.trans (((vt.pow 3).add (ug.mul wc)).symm)
  · exact hT.trans (((vT.pow 3).add (uG.mul wC)).symm)
  · exact (wc.pow 2).trans (ha.trans
      (((ug.mul_left 4).add (((sa.pow 2).mul_left 9).mul (vt.pow 2))).symm))
  · exact (wC.pow 2).trans (hA.trans
      (((uG.mul_left 4).add (((sA.pow 2).mul_left 9).mul (vT.pow 2))).symm))

theorem loc_nat (n : ℤ) (b : ℕ) : 0<b → Can n b → Loc n b := by
  induction b using Nat.recOnPosPrimePosCoprime with
  | prime_pow q k hq hk =>
    rw [Nat.cast_pow]
    intro _ hc
    by_cases e : q=2
    · subst q
      simpa only [Nat.cast_ofNat] using loc_two n k
    by_cases d : q=3
    · subst q
      norm_num only [Nat.cast_ofNat] at hc ⊢
      exact loc_three hk hc
    have : Fact q.Prime := ⟨hq⟩
    have h2 := hq.two_le
    have h4 : q ≠ 4 := by rintro rfl;exact (by decide : ¬ Nat.Prime 4) hq
    exact loc_large (by omega) n k
  | zero => intro h;omega
  | one =>
    intro _ _
    rw [Nat.cast_one]
    exact ⟨1,0,0,0,isCoprime_one_left,Int.modEq_iff_dvd.mpr (one_dvd _),
      Int.modEq_iff_dvd.mpr (one_dvd _),0,Int.modEq_iff_dvd.mpr (one_dvd _)⟩
  | coprime a b ha hb hab ia ib =>
    rw [Nat.cast_mul]
    intro _ hc
    have h : IsCoprime (a:ℤ) b := Int.isCoprime_iff_nat_coprime.mpr (by simpa using hab)
    exact loc_mul h (ia (by omega) (fun d => hc (dvd_mul_of_dvd_left d _)))
      (ib (by omega) (fun d => hc (dvd_mul_of_dvd_right d _)))

theorem loc_all (hm : 0 < m) (hc : Can n m) : Loc n m := by
  have eq : (m.toNat:ℤ)=m := by omega
  simpa only [eq] using loc_nat n m.toNat (by omega) (by rwa [eq])

#print axioms loc_all
end ThreeCubesResearch.MarkedShift
