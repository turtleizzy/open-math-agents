import PairwisePrimeCofactorCore
import CubicResidueLifts

/-! Local seeds having at least two unit coordinates at every prime of their
prescribed modulus. -/
namespace ThreeCubesResearch.PairwisePrimeCofactorSeed
open PairwisePrimeCofactorCore SumOfThreeCubes

private def Good {R : Type*} [Zero R] (x y z : R) : Prop :=
  (x≠0 ∨ y≠0) ∧ (x≠0 ∨ z≠0) ∧ (y≠0 ∨ z≠0)

private theorem good_iff (p : ℕ) (x y z : ℤ) :
    Good (x:ZMod p) (y:ZMod p) (z:ZMod p) ↔ AtPrime p x y z := by
  simp only [Good,AtPrime,ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd]

private theorem repair {R : Type*} [Field R] {n x y z : R} (h : n=x^3+y^3+z^3) :
    ∃ a b c : R, n=a^3+b^3+c^3 ∧ Good a b c := by
  have replace (r : R) (hr : n=r^3) : ∃ a b c : R, n=a^3+b^3+c^3 ∧ Good a b c :=
    ⟨1,-1,r,by rw [hr];ring,by simp [Good]⟩
  by_cases hx : x=0
  · by_cases hy : y=0
    · exact replace z (by simpa [hx,hy] using h)
    by_cases hz : z=0
    · exact replace y (by simpa [hx,hz] using h)
    exact ⟨x,y,z,h,by simp [Good,hy,hz]⟩
  by_cases hy : y=0
  · by_cases hz : z=0
    · exact replace x (by simpa [hy,hz] using h)
    exact ⟨x,y,z,h,by simp [Good,hx,hz]⟩
  exact ⟨x,y,z,h,by simp [Good,hx,hy]⟩

private theorem copy {p : ℕ} {a b c x y z : ℤ} (good : AtPrime p a b c)
    (hx : x≡a [ZMOD (p:ℤ)]) (hy : y≡b [ZMOD (p:ℤ)]) (hz : z≡c [ZMOD (p:ℤ)]) :
    AtPrime p x y z := by
  rw [←good_iff] at good ⊢
  rwa [(ZMod.intCast_eq_intCast_iff ..).2 hx,(ZMod.intCast_eq_intCast_iff ..).2 hy,
    (ZMod.intCast_eq_intCast_iff ..).2 hz]

private theorem at_three (s : ℤ) (hs : ¬(3:ℤ)∣s) (e : ℕ) :
    ∃ a b c : ℤ, (3:ℤ)^e ∣ 114*s-(a^3+b^3+c^3) ∧ AtPrime 3 a b c := by
  have common (f : ℤ) (hf : f=1 ∨ f = -1) (hd : 9∣(114*s-2*f)-f) :
      ∃ a b c : ℤ, (3:ℤ)^e ∣ 114*s-(a^3+b^3+c^3) ∧ AtPrime 3 a b c := by
    have hfc : IsCoprime (3:ℤ) f := by rcases hf with rfl|rfl <;> norm_num [Int.isCoprime_iff_gcd_eq_one]
    obtain ⟨k,_,hk⟩ := CubicResidueLifts.at_three hfc hd e
    have pe : (3:ℤ)^e ∣ (114*s-2*f)-f*k^3 :=
      (pow_dvd_pow _ (by omega : e≤e+2)).trans hk
    refine ⟨f,f,f*k,?_,?_⟩
    · obtain ⟨l,hl⟩ := pe
      refine ⟨l,?_⟩
      rcases hf with rfl|rfl <;> linear_combination hl
    · rcases hf with rfl|rfl <;> norm_num [AtPrime]
  have alt : (9:ℤ)∣(114*s-2*1)-1 ∨ (9:ℤ)∣(114*s-2*(-1))-(-1) := by
    have eq : s%3+3*(s/3)=s := by omega
    by_cases h : s%3=1
    · right;exact ⟨38*(s/3)+13,by omega⟩
    · have hh : s%3=2 := by omega
      left;exact ⟨38*(s/3)+25,by omega⟩
  exact alt.elim (common 1 (Or.inl rfl)) (common (-1) (Or.inr rfl))

private theorem away {p : ℕ} (hp : p.Prime) (h3 : p≠3) (s : ℤ) (e : ℕ) :
    ∃ a b c : ℤ, (p:ℤ)^e ∣ 114*s-(a^3+b^3+c^3) ∧ AtPrime p a b c := by
  let : Fact p.Prime := ⟨hp⟩
  let n : ℤ := 114*s
  have ad : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]) := by
    rintro (h|h) <;> simp [n,Int.ModEq] at h <;> omega
  by_cases div : (p:ℤ)∣n
  · obtain ⟨k,hk,he⟩ := CubicResidueLifts.away_three hp h3 (f:=1) (r:=n+1)
      ⟨0,1,by ring⟩ (by simpa using div) e
    have lk : (k:ZMod p)=1 := by
      simpa using (ZMod.intCast_eq_intCast_iff k 1 p).2 (Int.modEq_iff_dvd.2 hk).symm
    refine ⟨k,-1,0,?_,(good_iff ..).1 ?_⟩
    · obtain ⟨l,hl⟩ := (pow_dvd_pow (p:ℤ) (by omega : e≤e+1)).trans he
      dsimp [n] at hl
      exact ⟨l,by linear_combination hl⟩
    · simp [Good,lk]
  obtain ⟨x,y,z,h⟩ := (LocalSolutions.finite_iff n).2 ad p hp.ne_zero
  obtain ⟨r,t,w,eq,good⟩ := repair h
  let a : ℤ := r.val
  let b : ℤ := t.val
  let c : ℤ := w.val
  let f := a^3+b^3+c^3
  have fe : (n:ZMod p)=(f:ZMod p) := by simpa [f,a,b,c] using eq
  have nf : (p:ℤ)∣n-f := (Int.modEq_iff_dvd.1 ((ZMod.intCast_eq_intCast_iff ..).1 fe).symm)
  have co : IsCoprime (p:ℤ) n :=
    (Int.prime_iff_natAbs_prime.2 (by simpa using hp) : Prime (p:ℤ)).coprime_iff_not_dvd.2 div
  obtain ⟨k,hk,he⟩ := CubicResidueLifts.away_three hp h3 (CubicValueCRT.transfer_coprime co nf) nf e
  have lk : (k:ZMod p)=1 := by
    simpa using (ZMod.intCast_eq_intCast_iff k 1 p).2 (Int.modEq_iff_dvd.2 hk).symm
  refine ⟨k*a,k*b,k*c,?_,(good_iff ..).1 ?_⟩
  · have hh := (pow_dvd_pow (p:ℤ) (by omega : e≤e+1)).trans he
    dsimp [f,n] at hh
    obtain ⟨l,hl⟩ := hh
    exact ⟨l,by linear_combination hl⟩
  · simpa [a,b,c,lk] using good

private def Seed (n : ℤ) (m : ℕ) : Prop :=
  ∃ a b c : ℤ, n≡a^3+b^3+c^3 [ZMOD (m:ℤ)] ∧
    ∀ q : ℕ, q.Prime → q∣m → AtPrime q a b c

private theorem crt {a b : ℤ} (cop : IsCoprime a b) (x y : ℤ) :
    ∃ z : ℤ, z≡x [ZMOD a] ∧ z≡y [ZMOD b] := by
  obtain ⟨i,j,h⟩ := cop
  exact ⟨x+i*a*(y-x),Int.modEq_iff_dvd.2 ⟨-i*(y-x),by ring⟩,
    Int.modEq_iff_dvd.2 ⟨j*(y-x),by linear_combination -(y-x)*h⟩⟩

private theorem combine {a b : ℕ} {n : ℤ} (hab : a.Coprime b)
    (ha : Seed n a) (hb : Seed n b) : Seed n (a*b) := by
  obtain ⟨x,y,z,eA,hA⟩ := ha; obtain ⟨u,v,w,eB,hB⟩ := hb
  have cop : IsCoprime (a:ℤ) (b:ℤ) := Int.isCoprime_iff_nat_coprime.2 (by simpa using hab)
  obtain ⟨X,xa,xb⟩ := crt cop x u
  obtain ⟨Y,ya,yb⟩ := crt cop y v
  obtain ⟨Z,za,zb⟩ := crt cop z w
  refine ⟨X,Y,Z,?_,?_⟩
  · rw [Nat.cast_mul]
    exact Int.modEq_iff_dvd.2 (cop.mul_dvd
      (Int.modEq_iff_dvd.1 (eA.trans ((((xa.pow 3).add (ya.pow 3)).add (za.pow 3)).symm)))
      (Int.modEq_iff_dvd.1 (eB.trans ((((xb.pow 3).add (yb.pow 3)).add (zb.pow 3)).symm))))
  · intro q hq hdiv
    rcases hq.dvd_mul.1 hdiv with qa|qb
    · have d := Int.natCast_dvd_natCast.2 qa
      exact copy (hA q hq qa) (xa.of_dvd d) (ya.of_dvd d) (za.of_dvd d)
    · have d := Int.natCast_dvd_natCast.2 qb
      exact copy (hB q hq qb) (xb.of_dvd d) (yb.of_dvd d) (zb.of_dvd d)

private theorem seed (s : ℤ) (hs : ¬(3:ℤ)∣s) (m : ℕ) (hm : m≠0) : Seed (114*s) m := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => contradiction
  | one =>
    exact ⟨0,0,0,by simp [Int.ModEq],fun q hq d => (hq.not_dvd_one d).elim⟩
  | prime_pow p e hp he =>
    obtain ⟨a,b,c,h,g⟩ : ∃ a b c : ℤ, (p:ℤ)^e ∣ 114*s-(a^3+b^3+c^3) ∧ AtPrime p a b c := by
      by_cases h : p=3
      · subst p;exact at_three s hs e
      · exact away hp h s e
    refine ⟨a,b,c,?_,?_⟩
    · exact (Int.modEq_iff_dvd.2 (by simpa using h : ((p^e:ℕ):ℤ) ∣ _)).symm
    · intro q hq dq
      have eq := (Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow dq)
      simpa [eq] using g
  | coprime a b ha hb hab ihA ihB => exact combine hab (ihA (by omega)) (ihB (by omega))

/-- The third lift can be chosen arbitrarily far above the second while all
prime-power residues and all required pairs of units are retained. -/
theorem positive_seed (s : ℤ) (hs : ¬(3:ℤ)∣s) (m : ℕ) (hm : m≠0) :
    ∃ a b c : ℤ, 0<a ∧ 0<b ∧ 2*b<c ∧ 114*s≡a^3+b^3+c^3 [ZMOD (m:ℤ)] ∧
      ∀ q : ℕ, q.Prime → q∣m → AtPrime q a b c := by
  obtain ⟨x,y,z,eq,g⟩ := seed s hs m hm
  have pos : (0:ℤ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  let a := x%m+m
  let b := y%m+m
  let c := z%m+4*m
  have xa : a≡x [ZMOD (m:ℤ)] := by simp [a,Int.ModEq]
  have yb : b≡y [ZMOD (m:ℤ)] := by simp [b,Int.ModEq]
  have zc : c≡z [ZMOD (m:ℤ)] := by simp [c,Int.ModEq,Int.add_emod]
  have xp := Int.emod_nonneg x pos.ne'
  have yp := Int.emod_nonneg y pos.ne'
  have zp := Int.emod_nonneg z pos.ne'
  have ylt := Int.emod_lt_of_pos y pos
  refine ⟨a,b,c,by dsimp [a];omega,by dsimp [b];omega,by dsimp [b,c];omega,
    eq.trans ((((xa.pow 3).add (yb.pow 3)).add (zc.pow 3)).symm),?_⟩
  intro q hq hd
  have d := Int.natCast_dvd_natCast.2 hd
  exact copy (g q hq hd) (xa.of_dvd d) (yb.of_dvd d) (zc.of_dvd d)

#print axioms positive_seed
end ThreeCubesResearch.PairwisePrimeCofactorSeed
