import Dec26GUShanksLift
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! A signed terminal divisor, while retaining a free arithmetic progression for d. -/
namespace ThreeCubesResearch.GUShanks

theorem large_lift {N : ℤ} (hp : 0<N) (u H : ℤ) : ∃ d : ℤ, H<d ∧ d ≡ u [ZMOD N] := by
  let d := u%N+N*(|H|+1)
  refine ⟨d,?_,Int.modEq_iff_dvd.mpr ⟨u/N-(|H|+1),?_⟩⟩
  · have h := le_mul_of_one_le_left (show 0≤|H|+1 by have s:=abs_nonneg H; omega)
      (show 1≤N by omega)
    have e := Int.emod_nonneg u hp.ne'
    have s := le_abs_self H
    unfold d
    omega
  unfold d
  linear_combination -(Int.emod_add_mul_ediv u N)

variable {M b p : ℕ} {n : ℤ}

private theorem odd_power (hp : p.Prime) (hb : Odd b)
    (e : (p:ℤ) ≡ -1 [ZMOD (b:ℤ)]) :
    (Nat.card (ZMod p)ˣ).Coprime b := by
  let : Fact p.Prime := ⟨hp⟩
  rw [Nat.card_units,Nat.card_eq_fintype_card,ZMod.card]
  obtain ⟨k,hk⟩ := hb
  have bk : (b:ℤ)=2*(k:ℤ)+1 := by exact_mod_cast hk
  obtain ⟨v,hv⟩ := Int.modEq_iff_dvd.mp e
  have h : IsCoprime ((p:ℤ)-1) b :=
    ⟨k,1+v*k,by linear_combination bk-k*hv⟩
  have pp := hp.pos
  rw [Int.isCoprime_iff_nat_coprime] at h
  rwa [show ((p:ℤ)-1).natAbs=p-1 by omega,Int.natAbs_natCast] at h

private theorem lift_power (hp : p.Prime) (hn : n≠0) (hnp : n.natAbs < p)
    (hb : Odd b) (e : (p:ℤ) ≡ -1 [ZMOD (b:ℤ)]) (a : ℕ) :
    ∃ v : ℤ, (p:ℤ) ∣ 1+n^a*v^b := by
  let : Fact p.Prime := ⟨hp⟩
  have nc : (n:ZMod p)≠0 := by
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd,←Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hnp
  obtain ⟨v,hv⟩ := (Nat.Coprime.pow_left_bijective (G:=(ZMod p)ˣ) (odd_power hp hb e)).surjective
    (-(Units.mk0 ((n:ZMod p)^a) (pow_ne_zero _ nc))⁻¹)
  have vv : (v:ZMod p)^b= -((n:ZMod p)^a)⁻¹ := by
    simpa using congrArg (fun x : (ZMod p)ˣ => (x:ZMod p)) hv
  refine ⟨(v:ZMod p).val,?_⟩
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val,vv,mul_neg,mul_inv_cancel₀ (pow_ne_zero _ nc),add_neg_cancel]

theorem terminal_divisor (hm : M≠0) (hn : n≠0) (hb : Odd b) (a : ℕ) (r H : ℤ) :
    ∃ d E : ℤ, H<d ∧ |E|<d ∧ 0<E*n ∧ d ≡ r [ZMOD (M:ℤ)] ∧
      E ≡ 1 [ZMOD (M:ℤ)] ∧ E∣1+n^a*d^b := by
  have mp : (0:ℤ)<M := by omega
  rcases lt_or_gt_of_ne hn with neg|pos
  · have mb : M*b≠0 := mul_ne_zero hm hb.pos.ne'
    obtain ⟨p,hp,pp,e⟩ := Nat.forall_exists_prime_gt_and_zmodEq n.natAbs mb
      (show IsCoprime (-1:ℤ) (M*b:ℕ) from ⟨-1,0,by ring⟩)
    rw [Nat.cast_mul] at e
    have em := e.of_dvd (dvd_mul_right (M:ℤ) b)
    have eb := e.of_dvd (dvd_mul_left (b:ℤ) M)
    obtain ⟨v,hv⟩ := lift_power pp hn hp hb eb a
    obtain ⟨d,h,eq⟩ := large_lift (mul_pos mp (show 0<(p:ℤ) by omega))
      ((p+1:ℤ)*v-p*r) (max H p)
    have dr : d ≡ r [ZMOD (M:ℤ)] := by
      refine (eq.of_dvd (dvd_mul_right _ _)).trans ?_
      have t := ((em.add_right 1).mul_right v).sub (em.mul_right r)
      simpa using t
    have dv : d ≡ v [ZMOD (p:ℤ)] := by
      refine (eq.of_dvd (dvd_mul_left _ _)).trans ?_
      exact Int.modEq_iff_dvd.mpr ⟨r-v,by ring⟩
    refine ⟨d,-p,by omega,by rw [abs_neg,abs_of_nonneg (by omega : 0≤(p:ℤ))]; omega,mul_pos_of_neg_of_neg (by omega) neg,dr,
      by simpa using em.neg,?_⟩
    rw [neg_dvd]
    have t := Int.modEq_iff_dvd.mp (((dv.pow b).mul_left (n^a)).add_left 1)
    have h₁ := dvd_sub hv t
    rwa [sub_sub_cancel] at h₁
  obtain ⟨d,h,e⟩ := large_lift mp r (max H 1)
  exact ⟨d,1,by omega,by rw [abs_one];omega,by simpa, e,Int.ModEq.refl _,one_dvd _⟩

#print axioms terminal_divisor
end ThreeCubesResearch.GUShanks
