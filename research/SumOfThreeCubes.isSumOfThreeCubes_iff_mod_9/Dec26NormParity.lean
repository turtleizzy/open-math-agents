import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A binary quadratic norm cannot have a coprime factor of Jacobi
symbol minus one, even if one side is scaled by a square. -/
namespace ThreeCubesResearch.NormParity
open scoped NumberTheorySymbols

private theorem size {a b : ℕ} (ha : 1 < a) (hn : a*b ≠ 0) : b < a*b := by
  have hb := Nat.pos_of_ne_zero (right_ne_zero_of_mul hn)
  simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right ha hb

theorem no_norm {K T : ℤ} {Q : ℕ} {x y z : ℤ}
    (hj : jacobiSym K Q = -1) (ht : IsCoprime T (Q:ℤ)) (hz : z≠0)
    (eq : x^2-K*y^2=Q*T*z^2) : False := by
  have hn : Q≠0 := by intro h; rw [h,jacobiSym.zero_right] at hj; contradiction
  obtain ⟨p,pr,pq,neg⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hj
  let : Fact p.Prime := ⟨pr⟩
  have pp := Nat.prime_iff_prime_int.mp pr
  have ip : (p:ℤ)∣Q := Int.natCast_dvd_natCast.mpr pq
  have d : (p:ℤ)∣x^2-K*y^2 := by rw [eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ip _) _
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := jacobiSym.prime_dvd_of_eq_neg_one neg d
  rw [hu,hv] at eq
  have e : (p:ℤ)^2 * (u^2-K*v^2) = Q*T*z^2 := by linear_combination eq
  by_cases h : (p:ℤ) ∣ z
  · obtain ⟨w,hw⟩ := h
    have w0 : w ≠ 0 := by intro hs; simp [hs] at hw; exact hz hw
    have lt : w.natAbs < z.natAbs := by
      rw [hw,Int.natAbs_mul,Int.natAbs_natCast]
      apply size pr.one_lt
      exact mul_ne_zero pr.ne_zero (Int.natAbs_ne_zero.mpr w0)
    have ee : u^2-K*v^2=Q*T*w^2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 pp.ne_zero)
      rw [e,hw]
      ring
    exact no_norm hj ht w0 ee
  · have pt : ¬(p:ℤ)∣T := fun h => pp.not_isUnit (ht.isUnit_of_dvd' h ip)
    have dd : (p:ℤ)^2 ∣ Q := by
      apply pp.pow_dvd_of_dvd_mul_right 2 pt
      apply pp.pow_dvd_of_dvd_mul_right 2 (show ¬(p:ℤ)∣z^2 from fun h' => h (pp.dvd_of_dvd_pow h'))
      rw [← e]
      exact dvd_mul_right _ _
    obtain ⟨m,hm⟩ : p^2 ∣ Q := by exact_mod_cast dd
    have mn : m ≠ 0 := right_ne_zero_of_mul (hm ▸ hn)
    have lt : m < Q := by
      rw [hm]
      exact size (one_lt_pow₀ pr.one_lt (by decide : (2:ℕ)≠0)) (hm ▸ hn)
    have hmj : jacobiSym K m = -1 := by
      rw [hm,jacobiSym.mul_right' K (pow_ne_zero 2 pr.ne_zero) mn,
        jacobiSym.pow_right,neg] at hj
      norm_num at hj
      exact hj
    have hmt := ht.of_isCoprime_of_dvd_right (Int.natCast_dvd_natCast.mpr
      (show m∣Q from hm ▸ dvd_mul_left m (p^2)))
    have ee : u^2-K*v^2=(m:ℤ)*T*z^2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 pp.ne_zero)
      rw [e,hm]
      push_cast
      ring
    exact no_norm hmj hmt hz ee
termination_by Q + z.natAbs
decreasing_by all_goals omega

private theorem signed_reciprocity {A : ℤ} {q : ℕ}
    (ha : A%4=3) (hq : q%4=3) :
    jacobiSym A q = -jacobiSym q A.natAbs := by
  by_cases h : 0≤A
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [Int.natAbs_natCast]
    exact jacobiSym.quadratic_reciprocity_three_mod_four (by omega) hq
  obtain ⟨n,he⟩ := Int.eq_ofNat_of_zero_le (show 0≤ -A by omega)
  have hA : A= -(n:ℤ) := by omega
  have oddq : Odd q := Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three hq)
  rw [hA,Int.natAbs_neg,Int.natAbs_natCast, jacobiSym.neg _ oddq,
    ZMod.χ₄_nat_three_mod_four hq, neg_one_mul,
    jacobiSym.quadratic_reciprocity_one_mod_four (by omega) oddq]

private theorem reverse_symbol {K R : ℤ} {q : ℕ} (hr : IsCoprime R K)
    (d : K ∣ R^2-q) : jacobiSym q K.natAbs = 1 := by
  have hm := Int.modEq_iff_dvd.mpr (Int.natAbs_dvd.mpr d)
  have ho := hr.of_isCoprime_of_dvd_right (Int.natAbs_dvd.mpr (dvd_refl K))
  rw [jacobiSym.mod_left' hm,jacobiSym.sq_one' (Int.isCoprime_iff_gcd_eq_one.mp ho)]

/-- A reciprocity obstruction. For Q=R²-aK the reverse symbol (Q/K)
is forced to be +1. The forward symbol is then -1. -/
theorem no_linked_norm_mul {K L Q R a b x y g : ℤ}
    (hk : K ≠ 0) (hl : 0 < L) (dl : L ∣ K) (hq : 0 < Q)
    (hk4 : (K*L)%4=3) (hq4 : Q%4=3)
    (hrk : IsCoprime R K) (hra : IsCoprime R a) (db : b ∣ K)
    (link : Q=R^2-a*K) (hg : g ≠ 0)
    (eq : x^2-(K*L)*y^2=Q*(b*L*R)*g^2) : False := by
  have h1 : IsCoprime K Q := by
    rw [link, sub_eq_add_neg, ← neg_mul]
    exact (hrk.symm.pow_right).add_mul_right_right (-a)
  have h2 : IsCoprime R Q := by
    rw [link, sub_eq_add_neg, add_comm, sq]
    exact (hra.mul_right hrk).neg_right.add_mul_right_right R
  obtain ⟨q,rfl⟩ := Int.eq_ofNat_of_zero_le hq.le
  refine no_norm (Q:=q) ?_ (((h1.of_isCoprime_of_dvd_left db).mul_left
    (h1.of_isCoprime_of_dvd_left dl)).mul_left h2) hg eq
  have hm : K ∣ R^2-q := ⟨a,by rw [link]; ring⟩
  rw [signed_reciprocity hk4 (by omega),Int.natAbs_mul,
    jacobiSym.mul_right' _ (Int.natAbs_ne_zero.mpr hk) (Int.natAbs_ne_zero.mpr hl.ne'),
    reverse_symbol hrk hm, reverse_symbol (hrk.of_isCoprime_of_dvd_right dl) (dvd_trans dl hm),
    one_mul]

theorem no_linked_norm {K Q R a b x y g : ℤ}
    (hk : 0 < K) (hq : 0 < Q) (hk4 : K%4=3) (hq4 : Q%4=3)
    (hrk : IsCoprime R K) (hra : IsCoprime R a) (db : b ∣ K)
    (link : Q=R^2-a*K) (hg : g ≠ 0)
    (eq : x^2-K*y^2=Q*(b*R)*g^2) : False := by
  exact no_linked_norm_mul (b:=b) (x:=x) (y:=y) hk.ne' zero_lt_one (one_dvd _) hq
    (by simpa using hk4) hq4 hrk hra db link hg (by simpa using eq)

end ThreeCubesResearch.NormParity
