import Dec26CubicTwo

/-! The twofold Frobenius on a Gauss sum gives the cubic character
of an inert rational prime. -/

namespace ThreeCubesResearch.CubicFrobenius
open MulChar AddChar Finset
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

def exponent (q : ℕ) := (q^2 - 1)/3

omit hq in
theorem exponents (h : q%3=2) :
    3 * exponent q + 1 = q^2 ∧ exponent q = (q-1)*((q+1)/3) := by
  obtain ⟨u,hu⟩ : 3∣q+1 := by omega
  have hq' : 3*((q-1)*u)+1=q^2 := by
    have hh : 3*((q-1)*u)+1=(q-1)*(q+1)+1 := by rw [hu];ring
    rw [hh]
    obtain ⟨k,he⟩ : ∃ k,q=k+1 := ⟨q-1,by omega⟩
    rw [he,Nat.add_sub_cancel]
    ring
  unfold exponent
  rw [hu, Nat.mul_div_cancel_left _ (by decide : 0<3)]
  omega

theorem nat_fermat {F : Type*} [Field F] [CharP F q] {t : ℕ}
    (ht : (t:F)≠0) (h : q%3=2) : (t:F)^exponent q=1 := by
  have hq0 := hq.out.pos
  have e : (t:F)^q=(t:F) := by rw [← frobenius_def,map_natCast]
  have e' : (t:F)^(q-1)=1 := by
    apply mul_right_cancel₀ ht
    rw [←pow_succ,Nat.sub_add_cancel hq0,one_mul,e]
  rw [(exponents h).2,pow_mul,e',one_pow]

theorem separated (ne : p≠q) : (q:ZMod p)≠0 := by
  rw [Ne,ZMod.natCast_eq_zero_iff,Nat.prime_dvd_prime_iff_eq hp.out hq.out]
  exact ne

variable {F : Type*} [Field F] [CharP F q]
include hq

theorem frob_twice (ne : p≠q) (h : q%3=2) {χ : MulChar (ZMod p) F}
    (hc : χ^3=1) (ψ : AddChar (ZMod p) F) :
    gaussSum χ ψ ^ (q^2) = χ q * gaussSum χ ψ := by
  have hu := isUnit_iff_ne_zero.mpr (separated ne)
  have eq : χ^(q^2)=χ := by
    rw [← (exponents h).1, pow_succ, pow_mul,hc,one_pow,one_mul]
  have cv : (χ (q:ZMod p))^3=1 := by
    rw [← MulChar.pow_apply' _ (by decide : (3:ℕ)≠0),hc, MulChar.one_apply hu]
  have unit := hu.pow 2
  have hsh := gaussSum_mulShift χ ψ unit.unit
  rw [unit.unit_spec] at hsh
  have cpp : χ ((q:ZMod p)^2) * χ (q:ZMod p) = 1 := by rw [map_pow,←pow_succ,cv]
  rw [sq,pow_mul,gaussSum_frob,gaussSum_frob,← pow_mul,← pow_mul,← sq,eq,
    AddChar.pow_mulShift,Nat.cast_pow]
  apply mul_left_cancel₀ (show χ ((q:ZMod p)^2)≠0 from (unit.map χ).ne_zero)
  rw [hsh,←mul_assoc,cpp,one_mul]

theorem gauss_cubic (ne : p≠q) (h : q%3=2) {χ : MulChar (ZMod p) F}
    (ho : orderOf χ=3) {ψ : AddChar (ZMod p) F} (hpψ : ψ.IsPrimitive) :
    (jacobiSum χ χ) ^ exponent q = χ q := by
  have hc : χ^3=1 := ho ▸ pow_orderOf_eq_one χ
  have cpp : (p:F) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff F q,Nat.prime_dvd_prime_iff_eq hq.out hp.out]
    exact Ne.symm ne
  have cv : χ≠1 := by intro he;rw [he,orderOf_one] at ho;omega
  have gne := gaussSum_ne_zero_of_nontrivial (by rwa [ZMod.card] : (Fintype.card (ZMod p):F)≠0) cv hpψ
  have e := gaussSum_pow_eq_prod_jacobiSum (show 2≤orderOf χ by omega) hpψ
  have hs : Ico 1 (3-1:ℕ)={1} := by ext i;simp
  rw [ho,MulChar.val_neg_one_eq_one_of_odd_order (by decide) hc,hs,prod_singleton,pow_one,
    ZMod.card,one_mul] at e
  have ff := frob_twice ne h hc ψ
  rw [← (exponents h).1,pow_succ,pow_mul,e,mul_pow,nat_fermat cpp h,one_mul] at ff
  exact mul_right_cancel₀ gne ff

end ThreeCubesResearch.CubicFrobenius
