import Dec30CBBlockMove
import Dec30CBNextConic

/-! Simultaneous extension to all even products and a family of squarefree levels with no exact lift on the starting conic. -/

namespace ThreeCubesResearch.Bridge

open NX.Toric

set_option maxHeartbeats 2500000

namespace Block

section Extend

variable {M : ℤ}

theorem congruent (S : Finset ℕ) (u : ↑S⊆Stream M) :
    (↑(∏ p∈S,p):ℤ)≡(-1)^S.card [ZMOD M] := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S h ih =>
    have a : p∈Stream M := u (by simp)
    have b : ↑S⊆Stream M := fun q hq => u (by simp [show q∈S from hq])
    have e : (p:ℤ)≡ -1 [ZMOD M] := (Int.modEq_of_dvd (by simpa using a.2 :
      M∣(p:ℤ)- -1)).symm
    rw [Finset.card_insert_of_notMem h,Finset.prod_insert h,Nat.cast_mul,pow_succ']
    exact e.mul (ih b)

/-- One infinite set works for all the rows at once. Every even finite
product preserves all the old cubed unit multipliers that are units there. -/
theorem extend (L : Finset Seed) (m : M≠0) :
    ∃ T : Set ℕ, T.Infinite ∧ T⊆Stream (72*M) ∧
      ∀ S : Finset ℕ, ↑S⊆T → Even S.card →
      let R := ∏ p∈S,p
      Clean (72*M) R ∧ 72*M∣(R:ℤ)-1 ∧
      ∀ P∈L, ∃ Q : Seed, P.Shift M R Q ∧
        (∀ s, IsCoprime s (R:ℤ) → P.Fits s → Q.Fits s ∧ LocalGrid (P.n*R) s) ∧
        (P.Fits 1 → Q.Fits 1) := by
  let K := 72*M*∏ P∈L,P.control
  have kn : K≠0 := mul_ne_zero (mul_ne_zero (by decide) m)
    (Finset.prod_ne_zero_iff.mpr fun P _ => P.control_ne)
  have l : 72*M∣K := dvd_mul_right _ _
  have f : M∣K := (dvd_mul_left _ _).trans l
  obtain ⟨T,u,h,g⟩ := family Seed.disc L (fun P _ => P.proper) kn
  have w : T⊆Stream (72*M) := fun p hp => ⟨(h hp).1,l.trans (h hp).2⟩
  refine ⟨T,u,w,?_⟩
  intro S i e
  let R := ∏ p∈S,p
  have j : Clean K R := clean (dvd_trans ⟨24*M,by ring⟩ l) S (i.trans h)
  have t := congruent S (i.trans w)
  rw [e.neg_one_pow] at t
  refine ⟨j.lower l,Int.modEq_iff_dvd.mp t.symm,?_⟩
  intro P b
  have d : P.control∣K := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem Seed.control b) _
  obtain ⟨Q,r⟩ := P.move d (dvd_refl K) j (g S i e P b)
  refine ⟨Q,r.lower f,?_,r.fits d j ⟨1,0,by ring⟩⟩
  intro s a h
  have z := r.fits d j a h
  exact ⟨z,by rw [←r.level];exact z.grid⟩

#check extend
#print axioms extend

end Extend

section Example

def sample : Seed where
  n := 17859
  a := 38809
  b := -1250
  c := -19700
  d := 9850
  nz := by decide
  pt := ⟨⟨by decide,by decide⟩,⟨-61,-113,-113,by decide⟩,by decide,by decide⟩

theorem sample_fits : sample.Fits 1 := by
  have i : IsCoprime (3:ℤ) 5953 := ⟨-1984,1,by decide⟩
  have f : Full 17859 38809 (-1250) (-19700) 9850 :=
    ⟨⟨by decide,(three (by decide)).crt
      (away_cube (s:=578) (by decide) ⟨1514,-147,by decide⟩ i) i⟩,
     ⟨by decide,(three (by decide)).crt
      (away_cube (s:=2678) (by decide) ⟨349,-157,by decide⟩ i) i⟩,
     by decide,(three (by decide)).crt
      (away_cube (s:=714) (by decide) ⟨2643,-317,by decide⟩ i) i⟩
  rw [← scale_one] at f
  exact f.tripled (by decide)

theorem squarefree_levels :
    ∃ T : Set ℕ, T.Infinite ∧ T⊆Stream (72*17859) ∧
      ∀ S : Finset ℕ, ↑S⊆T → Even S.card →
      let R := ∏ p∈S,p
      let n : ℤ := 17859*R
      Squarefree (17859*R) ∧ n%27=12 ∧ n%8=3 ∧
      3∣(5953*R).totient ∧
      (∃ a b c d, Mixed n a b c d ∧ 2*d+c=0 ∧ Full (3*n) a b c d) ∧
      (∀ a b c d, Mixed n a b c d → 2*d+c=0 → ¬Trivial a c) ∧
      Grid n (Full (3*n)) ∧ ∀ bad : Finset ℚ,
        Grid n (fun a b c d => Full (3*n) a b c d ∧ Free bad a c) := by
  obtain ⟨T,i,h,v⟩ := extend {sample} (M:=17859) (by decide)
  refine ⟨T,i,h,?_⟩
  intro S j e
  let R := ∏ p∈S,p
  obtain ⟨c,l,u⟩ := v S j e
  obtain ⟨Q,k,-,f⟩ := u sample (Finset.mem_singleton_self _)
  have g := f sample_fits
  have p : Nat.Prime 5953 := by norm_num
  have b : Nat.Coprime 17859 R := by
    have a : IsCoprime (17859:ℤ) R := c.free.of_isCoprime_of_dvd_left (by decide)
    simpa using Int.isCoprime_iff_nat_coprime.mp a
  have s : Squarefree (17859:ℕ) := by
    rw [show (17859:ℕ)=3*5953 by decide,Nat.squarefree_mul (by decide)]
    exact ⟨Nat.prime_three.squarefree,p.squarefree⟩
  have phi : 3∣(5953*R).totient := by
    apply dvd_trans _ (Nat.totient_dvd_of_dvd (dvd_mul_right 5953 R))
    rw [Nat.totient_prime p]
    decide
  have n : Q.n=17859*R := k.level
  have t : 2*Q.d+Q.c=0 := by
    have y := k.slope
    change -19700*Q.d=9850*Q.c at y
    omega
  change 72*17859∣(R:ℤ)-1 at l
  have a : (17859*(R:ℤ))%8=3 := by omega
  have z := g.full
  have w := Q.pt
  have y : Full (3*Q.n) Q.a Q.b Q.c Q.d := by rw [←scale_one];exact g
  rw [n] at z w y
  exact ⟨(Nat.squarefree_mul b).mpr ⟨s,c.sq⟩,by omega,a,phi,
    ⟨_,_,_,_,w,t,y⟩,fun _ _ _ _ h => Extract.no_conic (.inl a) h.row h.pr h.dn,z⟩

#check squarefree_levels
#print axioms sample_fits
#print axioms squarefree_levels

end Example

end Block

end ThreeCubesResearch.Bridge
