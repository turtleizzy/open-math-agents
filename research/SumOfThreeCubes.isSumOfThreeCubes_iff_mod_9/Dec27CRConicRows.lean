import Dec27CRConicSupply

/-! A single fixed cofactor, translation and residual constant work
for infinitely many prime-power conics. Solubility of any one conic
is exactly solubility on the corresponding row of the cubic surface. -/

namespace ThreeCubesResearch.CR
open ThreeCubesResearch.ID GUCone.Approx

variable {M b : ℤ} {p q d : ℕ}

theorem fixed_shift_rows (hp : p.Prime) (hpn : ¬ (p:ℤ) ∣ 3*M)
    (hr : RootBase (3*M) p) (hs : RootBase (3*M) q)
    (hn : ¬ ∃ y : ℤ, y^3=3*M) (hb : Bases p q) (hc : Nat.Coprime d (p*q))
    (hd0 : 0 < d) (h6 : (6:ℤ) ∣ d) (hb3 : 3 ∣ 1+b) (w : ℤ) (l N : ℕ) :
    ∃ j ≥ N, ∃ a m : ℤ, (p:ℤ) ∣ a ∧ M=9*a^3+(q:ℤ)^j*m ∧
      ∀ I : ℕ, ∃ i ≥ I, ∃ z k : ℤ,
        Marked M ((p:ℤ)^i*q^j) z b w d p q l ∧ (p:ℤ)^i*q^j+z=3*(a+(q:ℤ)^j*k) ∧
        ((∃ c V : ℤ, ShiftConic ((p:ℤ)^i) ((q:ℤ)^j) z a k m c V) ↔
         ∃ x y : ℤ, x+y=(p:ℤ)^i*q^j ∧ x^3+y^3+z^3=3*M) := by
  obtain ⟨j,hj,hh⟩ := raw_supply hr hs hn hb hc hd0 h6 hb3 w l N
  have hp0 := zero_lt_one.trans hb.pgt
  have hq0 := zero_lt_one.trans hb.qgt
  have hQ : 0 < (q:ℤ)^j := by positivity
  have hco : IsCoprime (p:ℤ) (q:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
    exact hb.cop
  have hco' : IsCoprime (p:ℤ) ((q:ℤ)^j) := hco.pow_right
  choose s hbound z hz using hh
  choose A hA using fun l => (hz l).res
  obtain ⟨b',hb'⟩ := fixed_residue hQ A
  obtain ⟨a,hap,haq⟩ := crt hco' 0 b'
  have ha : (p:ℤ) ∣ a := by simpa using hap.symm.dvd
  have hchoice (L : ℕ) : ∃ i ≥ L, ∃ z k : ℤ,
      Marked M ((p:ℤ)^i*q^j) z b w d p q l ∧ (p:ℤ)^i*q^j+z=3*(a+(q:ℤ)^j*k) := by
    obtain ⟨l,hl,hl'⟩ := hb' L
    obtain ⟨k,hk⟩ := (haq.trans hl'.symm).dvd
    exact ⟨s l,hl.trans (hbound l),z l,k,hz l,by linear_combination hA l + 3*hk⟩
  obtain ⟨_,_,_,_,hw,hw'⟩ := hchoice 0
  obtain ⟨m,hm⟩ := hw.toRaw.fixed hw'
  refine ⟨j,hj,a,m,ha,hm,?_⟩
  intro I
  obtain ⟨i,hi,z,k,hz,hk⟩ := hchoice (I+(12*|a|).natAbs+1)
  have hbig : 12*|a| ≤ (p:ℤ)^i*q^j := by
    have ht : (12*|a|).natAbs < p^i :=
      lt_of_le_of_lt (by omega : (12*|a|).natAbs ≤ i) (Nat.lt_pow_self hp.one_lt)
    have hv : abs (12*|a|) < (p:ℤ)^i := by
      rw [←Int.natCast_natAbs]
      exact_mod_cast ht
    exact ((le_abs_self _).trans hv.le).trans
      (le_mul_of_one_le_right (by positivity) (by omega))
  refine ⟨i,by omega,z,k,hz,hk,?_⟩
  constructor
  · rintro ⟨c,V,he⟩
    exact hz.toRaw.shift_decode (Nat.prime_iff_prime_int.mp hp) (by positivity) rfl
      (by omega) hQ hco' hpn hk ha hbig hm he
  rintro ⟨x,y,hxy,he⟩
  refine ⟨k,x-y,shift_conic_identity hQ hk hm ?_⟩
  rw [←hxy,←he]
  ring

#print axioms fixed_shift_rows
end ThreeCubesResearch.CR
