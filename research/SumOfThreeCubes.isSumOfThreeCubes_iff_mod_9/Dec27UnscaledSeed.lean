import Dec27UnscaledPower
import Dec27UnscaledFit

/-! Patching the two binary norm values without imposing any restrictions on n
at the ramified primes other than the original test modulo 9. -/
namespace ThreeCubesResearch.Unscaled
open GUCone.Approx

variable {n m r s z a b c d : ℤ}

theorem bin_congr {a' b' : ℤ} (h : a ≡ a' [ZMOD m]) (k : b ≡ b' [ZMOD m]) :
    bin n a b ≡ bin n a' b' [ZMOD m] := (h.pow 3).add ((k.pow 3).mul_left _)

theorem Seed.join {a' b' c' d' s' : ℤ} (h : Seed n s m a b c d)
    (f : Seed n s' r a' b' c' d') (co : IsCoprime m r)
    (e : z ≡ s [ZMOD m]) (u : z ≡ s' [ZMOD r]) :
    ∃ A B C D : ℤ, Seed n z (m*r) A B C D := by
  obtain ⟨A,am,ar⟩ := crt co a a'
  obtain ⟨B,bm,br⟩ := crt co b b'
  obtain ⟨C,cm,cr⟩ := crt co c c'
  obtain ⟨D,dm,dr⟩ := crt co d d'
  have xm := bin_congr (n:=n) am bm
  have ym := bin_congr (n:=n) cm dm
  have xr := bin_congr (n:=n) ar br
  have yr := bin_congr (n:=n) cr dr
  exact ⟨A,B,C,D,(coprime_mod xm h.ux).mul_left (coprime_mod xr f.ux),
    (coprime_mod ym h.uy).mul_left (coprime_mod yr f.uy),
    Int.modEq_iff_dvd.mpr (co.mul_dvd ((val_congr e xm ym).trans h.eq).dvd
      ((val_congr u xr yr).trans f.eq).dvd)⟩

theorem Seed.across (h : Seed n s m a b c d) (e : z ≡ s [ZMOD m]) (u : r∣m) :
    Seed n z r a b c d :=
  ⟨coprime_factor h.ux u, coprime_factor h.uy u,
    ((val_congr e (Int.ModEq.refl _) (Int.ModEq.refl _)).trans h.eq).of_dvd u⟩

theorem tame (n : ℤ) (M : ℕ) (hm : M≠0) (hc : ¬3∣M) :
    ∃ a b c d : ℤ, Seed n n M a b c d := by
  induction M using Nat.recOnPrimePow with
  | zero => contradiction
  | one =>
    rw [Nat.cast_one]
    exact ⟨0,0,0,0,isCoprime_one_left,isCoprime_one_left,Int.modEq_iff_dvd.mpr (one_dvd _)⟩
  | prime_pow_mul a p k hp nd _ ih =>
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨a₁,b₁,c₁,d₁,H⟩ := ih (right_ne_zero_of_mul hm)
      (fun bad => hc (dvd_mul_of_dvd_right bad _))
    rw [Nat.cast_mul,Nat.cast_pow]
    by_cases hk : k=0
    · rw [hk,pow_zero,one_mul]
      exact ⟨_,_,_,_,H⟩
    have np : p≠3 := by
      rintro rfl
      exact hc (dvd_mul_of_dvd_left (dvd_pow_self _ hk) _)
    obtain ⟨_,_,_,_,G⟩ := power np n k
    have co : IsCoprime (p:ℤ) (a:ℤ) := by
      rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
      exact hp.coprime_iff_not_dvd.mpr nd
    exact G.join H co.pow_left (Int.ModEq.refl _) (Int.ModEq.refl _)

theorem prepared (h4 : n%9≠4) (h5 : n%9≠5) (U : ℕ) (hu : U≠0) (hc : ¬3∣U)
    (k : ℕ) :
    ∃ d q c w l a b e f : ℤ, Scale n d q c ∧ 3∣q*l ∧
      P c l*w ≡ top d q c l 1 [ZMOD 3^k] ∧
      ∀ S : ℤ, S ≡ q*w [ZMOD 3^k] → S ≡ n [ZMOD (U:ℤ)] →
        Seed n S (3^k*U) a b e f := by
  obtain ⟨d,q,c,w,x,y,sc,hx,hy,hw,hv⟩ := scaled h4 h5 k
  obtain ⟨l,hl,he⟩ := sc.fit hw k
  obtain ⟨A,B,C,D,T⟩ := tame n U hu hc
  have J : Seed n (q*w) (3^k) x 0 y 0 := by
    constructor <;> simp only [bin,show (0:ℤ)^3=0 by decide,mul_zero,add_zero,hx.cube,hy.cube]
    · exact hx.unit _
    · exact hy.unit _
    exact hv
  have co : IsCoprime (3^k:ℤ) U := (three (by exact_mod_cast hc : ¬ (3:ℤ)∣U)).pow_left
  obtain ⟨S,es,eu⟩ := crt co (q*w) n
  obtain ⟨a,b,e,f,F⟩ := J.join T co es eu
  refine ⟨d,q,c,w,l,a,b,e,f,sc,hl,he,fun Z ez ez' => F.across ?_ dvd_rfl⟩
  exact Int.modEq_iff_dvd.mpr (co.mul_dvd (ez.trans es.symm).dvd (ez'.trans eu.symm).dvd)

#print axioms prepared
end ThreeCubesResearch.Unscaled
