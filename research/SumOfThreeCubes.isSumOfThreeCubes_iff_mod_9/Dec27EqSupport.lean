import Dec27EqSplit

/-! Exactly the split moduli divide values of each quadratic orbit. -/
namespace ThreeCubesResearch.EqualTests
open Matrix Dec26GCMatrix

open CRSplit

structure Family (a b c : ℤ) : Prop where
  disc : 4*a-b^2=3*c^2
  con : ∀ h, 18 ∣ test a b h - 1
  coeff : c=3 ∨ c=12

variable {a b c m : ℤ}

theorem family (j : ℤ) : Family (27*rad j) (9*(2*j-1)) 3 := by
  refine ⟨by unfold rad;ring, ?_, Or.inl rfl⟩
  intro h
  obtain ⟨x,hx⟩ := Int.even_mul_pred_self h
  obtain ⟨y,hy⟩ := Int.even_mul_pred_self j
  refine ⟨3*x+h*(j+1)+9*y*h^2,?_⟩
  unfold test rad
  linear_combination 27*hx+81*h^2*hy

theorem family_even : Family 108 0 12 := by
  refine ⟨by decide, fun h => ⟨6*h^2,?_⟩,Or.inr rfl⟩
  unfold test
  ring

theorem Family.identity (u : Family a b c) (h : ℤ) :
    4*test a b h=(2+b*h)^2+3*(c*h)^2 := by
  unfold test
  linear_combination h^2*u.disc

theorem Family.grow (u : Family a b c) (h : ℤ) : h^2 < test a b h := by
  have eq := u.identity h
  rcases u.coeff with rfl|rfl <;> by_cases z : h=0
  all_goals first | (subst h;norm_num [test]) |
    nlinarith [sq_nonneg (2+b*h),sq_pos_of_ne_zero z]

theorem Family.unit (u : Family a b c) (hs : Split m) : IsCoprime m c := by
  rcases u.coeff with rfl|rfl
  · exact hs.three
  · exact hs.two.mul_right hs.six

theorem Family.support (u : Family a b c) (h : ℤ) : Split (test a b h) := by
  intro p hp d
  have gt : 3<p := by
    have := hp.two_le
    have := u.con h
    by_contra! e
    interval_cases p <;> norm_num at d <;> omega
  have : Fact p.Prime := ⟨hp⟩
  by_contra e
  have sp : p%3=2 := by
    have nt : ¬ 3 ∣ p := by
      intro t
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp t
      omega
    omega
  have q : (2+(b:ZMod p)*h)^2+3*((c:ZMod p)*h)^2=0 := by
    have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
      (dvd_mul_of_dvd_right d 4)
    rw [u.identity] at he
    push_cast at he
    exact he
  obtain ⟨hx,hy⟩ := inert_norm hp gt sp q
  obtain ⟨h2,h3⟩ := prime_two_three hp gt
  have cn : (c:ZMod p)≠0 := by
    rcases u.coeff with rfl|rfl
    · exact_mod_cast h3
    · norm_num
      rw [show (12:ZMod p)=2*2*3 by ring]
      exact mul_ne_zero (mul_ne_zero h2 h2) h3
  rw [(mul_eq_zero.mp hy).resolve_left cn,mul_zero,add_zero] at hx
  exact h2 hx

theorem Family.moduli (u : Family a b c) (m L : ℤ) :
    Split m ↔ ∃ h : ℤ, m ∣ test a b h ∧ L < test a b h := by
  constructor
  · intro hs
    have z : m.natAbs≠0 := by
      intro hm
      have := hs 2 Nat.prime_two (by rw [show m=0 by omega];exact dvd_zero _)
      omega
    have sn : Split m.natAbs := fun p hp d => hs p hp (dvd_trans d (by simp))
    obtain ⟨x,hx⟩ := test_split u.disc z sn (u.unit sn)
    let h := x+(m.natAbs:ℤ)*(L.natAbs+x.natAbs+1)
    have q : h ≡ x [ZMOD m] := by
      apply Int.ModEq.symm
      apply Int.modEq_iff_dvd.mpr
      unfold h
      rw [add_sub_cancel_left]
      exact dvd_mul_of_dvd_left (by simp) _
    refine ⟨h,Int.modEq_zero_iff_dvd.mp ((test_mod q).trans (hx.of_dvd (by simp))),?_⟩
    have l : L<h := by
      unfold h
      nlinarith [show (1:ℤ) ≤ m.natAbs by omega,show -x≤(x.natAbs:ℤ) by omega,
        show L≤(L.natAbs:ℤ) by omega]
    exact lt_trans (lt_of_lt_of_le l (by nlinarith : h≤h^2)) (u.grow h)
  rintro ⟨h,d,_⟩ p hp dp
  exact u.support h p hp (dvd_trans dp d)

#print axioms family
#print axioms family_even
#print axioms Family.moduli

end ThreeCubesResearch.EqualTests
