import Dec27IDSplitPoint
import Dec27IDSplitResidue

/-! Restriction on both branches. For levels not divisible by 27,
the integral test can hold only on the two unit cube classes modulo nine. -/
namespace ThreeCubesResearch.ID.SplitForm

private theorem classes : ∀ a : ZMod 9, a^6=1 → a^3=1 ∨ a^3= -1 := by decide +kernel

variable {n X Y A E s z : ℤ}

theorem unit_sum (hn : ¬(27:ℤ)∣n) (hc : C n X Y A E=0 ∨ L n X Y A E=0)
    (he : E≠0) (hs : ¬(3:ℤ)∣s) (hz : s*Z n X Y A E=S A E*z) :
    (9:ℤ)∣n-1 ∨ (9:ℤ)∣n+1 := by
  obtain ⟨t,h⟩ := invariant he hz hc
  obtain ⟨m,q,hm,hq,h'⟩ := F_split (s:=s) (A:=A) (z:=z) (t:=t) he
  exact cube_cancel hn hs hm hq (h.trans h')

theorem divisible_sum {x y : ℤ} (hs : (3:ℤ)∣s) (hxy : x+y=s)
    (h : x^3+y^3+z^3=n) : (9:ℤ)∣n-z^3 ∧ ((9:ℤ)∣s → (27:ℤ)∣n-z^3) := by
  obtain ⟨a,ha⟩ := hs
  have ht : 3 ∣ x^2-x*y+y^2 := by
    refine ⟨3*a^2-x*y,?_⟩
    have he : x+y=3*a := hxy.trans ha
    linear_combination (x+y+3*a)*he
  obtain ⟨b,hb⟩ := ht
  have he : n-z^3=3*s*b := by
    linear_combination -h+(x^2-x*y+y^2)*hxy+s*hb
  refine ⟨⟨a*b,by linear_combination he+3*b*ha⟩,?_⟩
  rintro ⟨c,hc⟩
  exact ⟨c*b,by linear_combination he+3*b*hc⟩

theorem restriction (hn : ¬(27:ℤ)∣n) (hc : C n X Y A E=0 ∨ L n X Y A E=0)
    (hne : A*E*D n X Y A E ≠ 0)
    (hs : D n X Y A E*s=S A E) (hz : D n X Y A E*z=Z n X Y A E)
    (hq : s ∣ n-z^3) : (9:ℤ)∣n-1 ∨ (9:ℤ)∣n+1 := by
  have he := right_ne_zero_of_mul (left_ne_zero_of_mul hne)
  have e : s*Z n X Y A E=S A E*z := by linear_combination z*hs-s*hz
  by_cases hu : (3:ℤ)∣s
  · obtain ⟨x,y,hxy,h⟩ := integral hc hne hs hz hq
    obtain ⟨h9,h27⟩ := divisible_sum hu hxy h
    by_cases hz3 : (3:ℤ)∣z
    · have hnz : ¬(9:ℤ)∣s := by
        intro h
        exact hn (by simpa using dvd_add (h27 h) (pow_dvd_pow_of_dvd hz3 3))
      obtain ⟨u,rfl⟩ := hu
      obtain ⟨v,rfl⟩ := hz3
      exact unit_sum (s:=u) (z:=v) hn hc he (by omega) (mul_left_cancel₀
        (by decide : (3:ℤ)≠0) (by linear_combination e))
    have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd (z^6-1) 9).mpr (sixth hz3)
    have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd (n-z^3) 9).mpr h9
    push_cast at h1 h2
    rcases classes _ (sub_eq_zero.mp h1) with h|h
    · left
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp
      push_cast
      rw [sub_eq_zero.mp h2,h,sub_self]
    · right
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp
      push_cast
      rw [sub_eq_zero.mp h2,h,neg_add_cancel]
  exact unit_sum hn hc he hu e

#print axioms unit_sum
#print axioms restriction

end ThreeCubesResearch.ID.SplitForm
