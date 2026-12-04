import SquareAvoidAt72
import FormalConjectures.Wikipedia.SumOfThreeCubes
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! A fixed sixth-power twist and cancellation only at good primes of highly divisible levels. -/
namespace ThreeCubesResearch.RoughSixthPowerTransfer
open SumOfThreeCubes

def residual (n a : ℤ) := a*(648*n-a^3)

theorem sixth_twist (n a : ℤ) :
    IsSumOfThreeCubes (residual n a ^ 6 * (6^6*n)) := by
  let k := 648*n-a^3
  refine ⟨k^3+12*a^3*k^2+36*a^6*k+24*a^9,
    -12*a^3*k^2-36*a^6*k-24*a^9, -k^3-12*a^3*k^2-12*a^6*k, ?_⟩
  dsimp [k, residual]
  ring

def firstNumerator (a k : ℤ) := k^3+12*a^3*k^2+36*a^6*k+24*a^9

private theorem transfer_unit {x y d : ℤ} (h : IsCoprime x d) (dv : d ∣ y-x) :
    IsCoprime y d := by
  obtain ⟨a,b,e⟩ := h
  obtain ⟨v,f⟩ := dv
  exact ⟨a,b-a*v,by linear_combination e+a*f⟩

theorem exact_first_denominator {a k : ℤ} (ha : a≠0) (hk : k≠0)
    (hk6 : IsCoprime k 6) (hac : IsCoprime a k) :
    (((firstNumerator a k:ℤ):ℚ)/((6*a*k)^2:ℤ)).den=(6*a.natAbs*k.natAbs)^2 := by
  have hc6 : IsCoprime (firstNumerator a k) 6 := by
    exact transfer_unit (x:=k^3) hk6.pow_left
      ⟨2*a^3*k^2+6*a^6*k+4*a^9,by unfold firstNumerator; ring⟩
  have hca : IsCoprime (firstNumerator a k) a := by
    exact transfer_unit (x:=k^3) hac.symm.pow_left
      ⟨12*a^2*k^2+36*a^5*k+24*a^8,by unfold firstNumerator; ring⟩
  have h24 : IsCoprime (24:ℤ) k :=
    (hk6.symm.pow_left (m:=3)).of_isCoprime_of_dvd_left (by decide : (24:ℤ) ∣ 6^3)
  have hck : IsCoprime (firstNumerator a k) k := by
    exact transfer_unit (x:=24*a^9) (h24.mul_left hac.pow_left)
      ⟨k^2+12*a^3*k+36*a^6,by unfold firstNumerator; ring⟩
  have hc : IsCoprime (firstNumerator a k) ((6*a*k)^2) :=
    ((hc6.mul_right hca).mul_right hck).pow_right
  have hd : (6*a*k)^2≠0 := pow_ne_zero _ (mul_ne_zero (mul_ne_zero (by norm_num) ha) hk)
  rw [← Rat.divInt_eq_div,Rat.den_divInt,if_neg hd,Int.isCoprime_iff_gcd_eq_one.mp hc.symm,Nat.div_one]
  simp [Int.natAbs_pow,Int.natAbs_mul]

private def selector (n : ℤ) (M : ℕ) : ℤ := 2*(648*n-1)^((M+2).factorial)-1

private theorem local_selector {n : ℤ} {M p : ℕ} (hp : p.Prime) (hle : p ≤ M) :
    ((residual n (selector n M):ℤ):ZMod p) ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let v := (648*(n:ZMod p)-1)
  have hd : p-1 ∣ (M+2).factorial := Nat.dvd_factorial (by have := hp.two_le; omega) (by omega)
  simp only [residual,Int.cast_mul,Int.cast_sub,Int.cast_pow,Int.cast_ofNat]
  by_cases hv : v=0
  · have he : (648*(n:ZMod p)-1)=0 := hv
    have hs : ((selector n M:ℤ):ZMod p) = -1 := by
      unfold selector
      push_cast
      rw [he, zero_pow (Nat.factorial_ne_zero _)]
      ring
    have h2 : (2:ZMod p) ≠ 0 := by
      intro e
      have ee : (648:ZMod p)=0 := by linear_combination 324 * e
      rw [ee,zero_mul,zero_sub] at he
      exact (neg_ne_zero.mpr one_ne_zero) he
    rw [hs]
    apply mul_ne_zero (neg_ne_zero.mpr one_ne_zero)
    have eq : 648*(n:ZMod p)-(-1)^3=2 := by linear_combination he
    rwa [eq]
  · have he : v^((M+2).factorial)=1 := by
      obtain ⟨k,hk⟩ := hd
      rw [hk,pow_mul,ZMod.pow_card_sub_one_eq_one hv,one_pow]
    have hs : ((selector n M:ℤ):ZMod p)=1 := by
      unfold selector
      push_cast
      change 2*v^((M+2).factorial)-1=1
      rw [he]
      ring
    simpa [hs,v] using hv

/-- A positive parameter no larger than M avoids all its primes in the residual factor. -/
theorem bounded_parameter (n : ℤ) (M : ℕ) (hm : 0<M) :
    ∃ a : ℤ, 0<a ∧ a≤M ∧ M.Coprime (residual n a).natAbs := by
  let a0 := selector n M
  let a := (a0-1) % M + 1
  have hmz : (0:ℤ)<M := by exact_mod_cast hm
  have ha : a ≡ a0 [ZMOD (M:ℤ)] := by
    simpa [a] using (Int.mod_modEq (a0-1) (M:ℤ)).add_right 1
  have lo := Int.emod_nonneg (a0-1) (ne_of_gt hmz)
  have hi := Int.emod_lt_of_pos (a0-1) hmz
  refine ⟨a,by dsimp [a]; omega,by dsimp [a]; omega,?_⟩
  apply Nat.coprime_of_dvd
  intro p hp hpm hpd
  have hpM := Nat.le_of_dvd hm hpm
  have had := ha.of_dvd (by exact_mod_cast hpm : (p:ℤ) ∣ M)
  have hae : (a:ZMod p)=(a0:ZMod p) := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2
    (Int.modEq_iff_dvd.mp had)
  have dv : (p:ℤ) ∣ residual n a := Int.natAbs_dvd_natAbs.mp (by simpa using hpd)
  have z := (ZMod.intCast_zmod_eq_zero_iff_dvd (residual n a) p).2 dv
  apply local_selector (n:=n) hp hpM
  simpa only [residual,Int.cast_mul,Int.cast_sub,Int.cast_pow,Int.cast_ofNat,hae,a0] using z

theorem rough_sixth_twist (n : ℤ) (M : ℕ) (hm : 0<M) :
    ∃ d : ℕ, 0<d ∧ M.Coprime d ∧ IsSumOfThreeCubes ((d:ℤ)^6*(6^6*n)) := by
  obtain ⟨a,ha,_,hc⟩ := bounded_parameter n (2*M) (by omega)
  let r := residual n a
  have hr : 0 < r.natAbs := by
    by_contra! h
    have hz : (residual n a).natAbs=0 := by omega
    rw [hz, Nat.coprime_zero_right] at hc
    omega
  refine ⟨r.natAbs,hr,hc.coprime_mul_left,?_⟩
  · have eq : (r.natAbs:ℤ)^6=r^6 := by
      rw [Int.natCast_natAbs,Even.pow_abs (by decide : Even 6)]
    rw [eq]
    exact sixth_twist n a

def FixedTransfer : Prop := ∀ n : ℤ, ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) →
  IsSumOfThreeCubes (6^3*n) → IsSumOfThreeCubes n

def GoodSixthTransfer : Prop := ∃ B : ℕ, ∀ (p e : ℕ) (m : ℤ),
  p.Prime → B<p → 72 ∣ m → ¬(p:ℤ) ∣ m →
    IsSumOfThreeCubes ((p:ℤ)^(6*e)*m) → IsSumOfThreeCubes m

/-- To reach m it suffices to cancel along the divisor lattice of one represented twist. -/
theorem clear_power_twists (k : ℕ) (m : ℤ) (d : ℕ) (hd : 0<d)
    (cancel : ∀ p e q : ℕ, p.Prime → p∣d → q∣d → ¬p∣q →
      IsSumOfThreeCubes ((p:ℤ)^(k*e)*((q:ℤ)^k*m)) → IsSumOfThreeCubes ((q:ℤ)^k*m))
    (hr : IsSumOfThreeCubes ((d:ℤ)^k*m)) : IsSumOfThreeCubes m := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h1 : d=1
    · simpa [h1] using hr
    let p := d.minFac
    have hp := Nat.minFac_prime h1
    have hpd : p∣d := Nat.minFac_dvd d
    obtain ⟨e,q,hpq,de⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' p hp.ne_one
    have he : 0<e := by
      by_contra! eh
      have : e=0 := by omega
      simp [this] at de
      exact hpq (de ▸ hpd)
    have hq : 0<q := by
      by_contra! h
      have eq : q=0 := by omega
      rw [eq,mul_zero] at de
      omega
    have hlt : q<d := de ▸ lt_mul_of_one_lt_left hq (one_lt_pow₀ hp.one_lt he.ne')
    have hqd : q∣d := de ▸ dvd_mul_left _ _
    have hstep : IsSumOfThreeCubes ((p:ℤ)^(k*e)*((q:ℤ)^k*m)) := by
      convert hr using 1
      rw [de]; push_cast; rw [mul_pow,←pow_mul,mul_comm e k]; ring
    exact ih q hlt hq (fun l e r hl hld hrd => cancel l e r hl (hld.trans hqd) (hrd.trans hqd))
      (cancel p e q hp hpd hqd hpq hstep)

theorem coprime_power (k : ℕ) {p q : ℕ} {m : ℤ} (hp : p.Prime) (hpq : ¬p∣q) (hn : ¬(p:ℤ)∣m) :
    ¬(p:ℤ)∣(q:ℤ)^k*m := by
  have hpz := Nat.prime_iff_prime_int.mp hp
  intro h
  rcases hpz.dvd_mul.mp h with hqk | hm0
  · have hqz := hpz.dvd_of_dvd_pow hqk
    exact hpq (by exact_mod_cast hqz)
  · exact hn hm0

private theorem clear {B : ℕ}
    (cancel : ∀ (p e : ℕ) (m : ℤ), p.Prime → B<p → 72 ∣ m → ¬(p:ℤ) ∣ m →
      IsSumOfThreeCubes ((p:ℤ)^(6*e)*m) → IsSumOfThreeCubes m)
    (m : ℤ) (hm : 72 ∣ m) (d : ℕ) (hd : 0<d)
    (hg : ∀ p : ℕ, p.Prime → p∣d → B<p ∧ ¬(p:ℤ) ∣ m)
    (hr : IsSumOfThreeCubes ((d:ℤ)^6*m)) : IsSumOfThreeCubes m := by
  apply clear_power_twists 6 m d hd _ hr
  intro p e q hp hpd _ hpq
  obtain ⟨hb,hn⟩ := hg p hp hpd
  exact cancel p e _ hp hb (dvd_mul_of_dvd_right hm _) (coprime_power 6 hp hpq hn)

theorem prime_above_cutoff {B d p : ℕ} {m : ℤ} (hc : (B.factorial*m.natAbs).Coprime d)
    (hp : p.Prime) (hpd : p∣d) : B<p ∧ ¬(p:ℤ)∣m := by
  have hpm : ¬p∣B.factorial*m.natAbs := by
    intro he
    exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd he hpd)
  constructor
  · by_contra! hle
    exact hpm (dvd_mul_of_dvd_left (Nat.dvd_factorial hp.pos hle) _)
  · intro h
    have hm' : p ∣ m.natAbs := by simpa using (Int.natAbs_dvd_natAbs.mpr h)
    exact hpm (dvd_mul_of_dvd_right hm' _)

theorem fixed_multiple (hg : GoodSixthTransfer) (n : ℤ) :
    IsSumOfThreeCubes (72*n) := by
  by_cases nz : n=0
  · exact ⟨0,0,0,by simp [nz]⟩
  obtain ⟨B, cancel⟩ := hg
  let m := 72*n
  have hm : m≠0 := mul_ne_zero (by norm_num) nz
  let M := B.factorial*m.natAbs
  obtain ⟨d,hd,hc,hr⟩ := SquareAvoidAt72.exists_avoiding n M (Nat.mul_pos (Nat.factorial_pos _) (Int.natAbs_pos.mpr hm))
  exact clear cancel m (dvd_mul_right _ _) d hd (fun _ hp hpd => prime_above_cutoff hc hp hpd) hr

theorem good_iff_all_fixed_multiples :
    GoodSixthTransfer ↔ ∀ n : ℤ, IsSumOfThreeCubes (72*n) := by
  refine ⟨fixed_multiple, fun allm => ⟨3,?_⟩⟩
  intro p e m hp hb hm hprime hr
  obtain ⟨u,rfl⟩ := hm
  exact allm u

theorem sufficient (hf : FixedTransfer) (hg : GoodSixthTransfer) (n : ℤ) :
    IsSumOfThreeCubes n ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) :=
  ⟨mod_9_of_isSumOfThreeCubes n, fun hn => hf n hn (by convert fixed_multiple hg (3*n) using 1; ring)⟩

theorem equivalence :
    (∀ n : ℤ, IsSumOfThreeCubes n ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) ↔
    FixedTransfer ∧ GoodSixthTransfer := by
  refine ⟨fun h => ⟨fun n hn _ => (h n).2 hn,good_iff_all_fixed_multiples.mpr ?_⟩,
    fun h => sufficient h.1 h.2⟩
  intro n
  apply (h _).2
  have hz : (72*n:ℤ)%9=0 := by omega
  change ¬ ((72*n:ℤ)%9=4%9 ∨ (72*n:ℤ)%9=5%9)
  omega

#print axioms equivalence
end ThreeCubesResearch.RoughSixthPowerTransfer
