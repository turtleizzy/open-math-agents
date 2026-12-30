import Dec30CBNextAvoid

/-! Infinite families outside the earlier totient hypotheses, with an obstruction on their first conic. -/

namespace ThreeCubesResearch.Bridge

open NX.Toric NX.Toric.Six

set_option maxHeartbeats 2500000

namespace Extract

namespace Levels

variable {d t n w : ℤ}

theorem residues (h : Source 1 t (-d) n) (v : d%24=5) :
    n%8=3 ∧ ∃ w, n=3*w ∧ w%9=4 := by
  have k := h.eqn
  have r : d ≡ 5 [ZMOD 8] := by unfold Int.ModEq;norm_num;omega
  have i : d^3 ≡ 5 [ZMOD 8] := (r.pow 3).trans (by decide)
  unfold Int.ModEq at i
  obtain ⟨q,j⟩ : 8∣d^3-5 := by omega
  have e : P t=d^3*n := by unfold P;unfold sextic at k;linear_combination -k
  have m : 8 ∣ 5*n+1 := ⟨t^6+t^3-q*n,by unfold P at e;linear_combination -e-n*j⟩
  refine ⟨by omega,?_⟩
  obtain ⟨w,x,y,f,g,-⟩ := h.seed
  obtain ⟨a,b⟩ := cubed (show (-d)%3=1 by omega)
  have u : 9∣sextic 1 t-n := ⟨a*n,by linear_combination k+n*b⟩
  have z := residue h.one h.two
  exact ⟨w,by omega,f⟩

theorem progression (hd : 0<d) (v : d%24=5) (c : IsCoprime d 489)
    (r : ∃ x : ℤ, d^3 ∣ P x) (bad : Finset ℚ) (h : ℤ) :
    ∃ t n w : ℤ, 0<t ∧ 0<n ∧ h<n ∧ Source 1 t (-d) n ∧
      n=3*w ∧ w%9=4 ∧ n%8=3 ∧ (163:ℤ)∣w ∧ 3∣w.natAbs.totient ∧ Free bad n 1 := by
  obtain ⟨x,f⟩ := r
  have dp : 0 < d^3 := by positivity
  obtain ⟨a,-,i,j⟩ := simultaneous dp (by decide) c.pow_left x 31 0
  obtain ⟨t,l,k,g⟩ := avoid (show 0<d^3*489 by positivity) a (d^3*|h|+1) bad
  have new : 31 ≡ t [ZMOD 489] := j.trans (k.of_dvd (dvd_mul_left _ _))
  have cls : t%3=1 := by have z := new.of_dvd (show (3:ℤ)∣489 by decide)
                         unfold Int.ModEq at z
                         omega
  have di : d^3 ∣ P t := (congr (i.trans (k.of_dvd (dvd_mul_right _ _)))).dvd_iff.mp f
  obtain ⟨n,z⟩ := di
  have src : Source 1 t (-d) n := ⟨by decide,by decide,cls,isCoprime_one_left,
    by unfold sextic;unfold P at z;linear_combination -z⟩
  obtain ⟨m,w,e,b⟩ := residues src v
  have nn : |h|<n := by
    have tp : 1≤t := by have : 0≤d^3*|h| := by positivity
                        omega
    have q : t≤t^3 := by
      rw [show t^3=t*t^2 by ring]
      exact le_mul_of_one_le_right (by omega) (one_le_pow₀ tp)
    apply lt_of_mul_lt_mul_left _ dp.le
    rw [←z]
    unfold P
    nlinarith only [l,tp,q,sq_nonneg (t^3)]
  have dv : (163:ℤ)∣w := by
    have q : (163:ℤ)∣P t :=
      (congr (new.of_dvd (show (163:ℤ)∣489 by decide))).dvd_iff.mp (by unfold P;decide)
    have cp : IsCoprime 163 d := c.symm.of_isCoprime_of_dvd_left (by decide)
    have ci : IsCoprime (163:ℤ) 3 := ⟨1,-54,by decide⟩
    apply ci.dvd_of_dvd_mul_left
    apply (cp.pow_right (n:=3)).dvd_of_dvd_mul_left
    rw [←e,←z]
    exact q
  have phi : 3∣w.natAbs.totient := by
    apply dvd_trans _ (Nat.totient_dvd_of_dvd (Int.natCast_dvd.mp (show ((163:ℕ):ℤ)∣w from dv)))
    rw [Nat.totient_prime (by norm_num : Nat.Prime 163)]
    decide
  have : 0 ≤ d^3*|h| := by positivity
  exact ⟨t,n,w,by omega,lt_of_le_of_lt (abs_nonneg _) nn,lt_of_le_of_lt (le_abs_self _) nn,src,e,b,m,dv,phi,divide_free g z⟩

/-- Arbitrarily large levels in arbitrarily many cube classes, for every odd
power of five as denominator. No primitive point can lift on the seed conic. -/
theorem family (k : ℕ) (bad : Finset ℚ) (h : ℤ) :
    ∃ t n w : ℤ, 0<t ∧ 0<n ∧ h<n ∧ Source 1 t (-(5^(2*k+1))) n ∧
      n=3*w ∧ w%9=4 ∧ n%8=3 ∧ (163:ℤ)∣w ∧ 3∣w.natAbs.totient ∧ Free bad n 1 ∧
      (∀ a b c d, Mixed n a b c d → 2*d+c=0 → ¬Trivial a c) ∧
      Grid n (Full (3*n)) ∧ ∀ excluded : Finset ℚ,
      Grid n (fun a b c d => Full (3*n) a b c d ∧ Free excluded a c) := by
  have v : ((5:ℤ)^(2*k+1))%24=5 := by
    have i := (show (5:ℤ)^2 ≡ 1 [ZMOD 24] by decide).pow k
    rw [pow_succ,pow_mul]
    simpa [Int.ModEq] using (i.mul_right 5)
  have c : IsCoprime (5:ℤ) 489 := ⟨98,-1,by decide⟩
  have r : ∃ x : ℤ, ((5:ℤ)^(2*k+1))^3 ∣ P x := by
    obtain ⟨x,-,e⟩ := five (6*k+2)
    rw [←pow_mul,show (2*k+1)*3=6*k+2+1 by omega]
    exact ⟨x,e⟩
  obtain ⟨t,n,w,a,b,l,src,i,j,m,u,f,g⟩ := progression (by positivity) v c.pow_left r bad h
  exact ⟨t,n,w,a,b,l,src,i,j,m,u,f,g,
    fun _ _ _ _ p => no_conic (.inl m) p.row p.pr p.dn,src.grid⟩

#check family
#print axioms progression
#print axioms family
end Levels

end Extract

end ThreeCubesResearch.Bridge
