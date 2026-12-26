import Dec26RelationFamily

/-! Unbounded odd residuals with a forced even denominator that are
outside the norm group of the pure cubic field of two. -/
namespace ThreeCubesResearch.InertSymbol
open DyadicNorm NormAtTwo

theorem no_cleared {p : ℕ} (hp : p.Prime) (nc : ∀ x : ZMod p, x^3≠2)
    {D a b c w : ℤ} (dv : (p:ℤ)∣D) (low : ¬(p:ℤ)^3∣D)
    (hw : w≠0) (he : form a b c=D*w^3) : False := by
  have hpr := Nat.prime_iff_prime_int.mp hp
  have hh : (p:ℤ)∣form a b c := by rw [he]; exact dvd_mul_of_dvd_left dv _
  obtain ⟨⟨u,ha⟩,⟨v,hb⟩,⟨r,hc⟩⟩ := divides hp nc hh
  have hs : form a b c=(p:ℤ)^3*form u v r := by rw [ha,hb,hc,homogeneous]
  by_cases pw : (p:ℤ)∣w
  · obtain ⟨s,hw'⟩ := pw
    have sn : s≠0 := by rintro rfl; exact hw (by rw [hw',mul_zero])
    have h' : form u v r=D*s^3 := by
      apply mul_left_cancel₀ (pow_ne_zero 3 hpr.ne_zero)
      rw [←hs,he,hw'];ring
    exact no_cleared hp nc dv low sn h'
  · have cp : IsCoprime ((p:ℤ)^3) (w^3) :=
      (hpr.coprime_iff_not_dvd.mpr pw).pow_left.pow_right
    exact low (cp.dvd_of_dvd_mul_right ⟨form u v r,he.symm.trans hs⟩)
termination_by w.natAbs
decreasing_by
  rw [hw',Int.natAbs_mul,Int.natAbs_natCast]
  simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt (Int.natAbs_pos.mpr sn)

theorem no_norm {p : ℕ} (hp : p.Prime) (nc : ∀ x : ZMod p, x^3≠2)
    {D : ℤ} (dv : (p:ℤ)∣D) (low : ¬(p:ℤ)^3∣D)
    {a b c : ℚ} (hn : form a b c=D) : False := by
  let w : ℤ := (a.den:ℤ)*b.den*c.den
  have hw : w ≠ 0 := by
    unfold w
    have ha := a.den_nz
    have hb := b.den_nz
    have hc := c.den_nz
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast ha) (by exact_mod_cast hb)) (by exact_mod_cast hc)
  have he : form (a.num*b.den*c.den) (b.num*a.den*c.den) (c.num*a.den*b.den) = D*w^3 := by
    apply Int.cast_injective (α:=ℚ)
    have lift (u v t : ℤ) : ((form u v t:ℤ):ℚ) = form (u:ℚ) (v:ℚ) (t:ℚ) := by
      simp [form]
    rw [lift]
    unfold w
    push_cast
    rw [←Rat.mul_den_eq_num,←Rat.mul_den_eq_num,←Rat.mul_den_eq_num,←hn]
    unfold form
    ring
  exact no_cleared hp nc dv low hw he

theorem unbounded (B : ℤ) : ∃ D : ℤ, B<D ∧ D%9=2 ∧ ¬2∣D ∧
    (∃ a b : ℤ, (a/2:ℚ)^3+(b/2:ℚ)^3=D) ∧
    (∀ p : ℕ, ∀ [Fact p.Prime], ∃ x y : ℤ_[p], x^3+y^3=D) ∧
    (∀ a b c : ℚ, form a b c≠D) ∧
    (∀ x y : ℚ, x^3+y^3=D → 2∣x.den ∧ 2∣y.den) := by
  let k := 490*|B|+1
  let D := family 5 k
  have pos : 1≤k := by unfold k;have := abs_nonneg B;omega
  have gt : B<k := by unfold k;have := abs_nonneg B;have := le_abs_self B;omega
  have hk : ¬2∣k := by unfold k;omega
  have k5 : ¬(5:ℤ)∣k := by unfold k;omega
  have k6 : ¬2∣k^6 := fun h => hk (Int.prime_two.dvd_of_dvd_pow h)
  have he : D=2000+135*k^6 := by unfold D family;ring
  have hk49 : k ≡ 1 [ZMOD 49] := by unfold k; apply Int.modEq_iff_dvd.mpr;omega
  have h49 := hk49.pow 6
  change k^6%49=1^6%49 at h49
  norm_num at h49
  have h7 : (7:ℤ)∣D := by omega
  have hl : ¬(7:ℤ)^3∣D := by norm_num;omega
  refine ⟨D,?_,by omega,by omega,⟨4*5+3*k^3,4*5-3*k^3,half 5 k⟩,?_,?_,?_⟩
  · have := le_self_pow₀ pos (by decide : (6:ℕ)≠0)
    omega
  · intro p _
    have hm : ((-D:ℤ):ZMod 7)=0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_neg.mpr h7)
    obtain ⟨x,y,h⟩ := FixedCoordinateLocal.local_pair (-D) (by omega)
      (by rw [hm];decide +kernel) p
    exact ⟨-x,-y,by push_cast at h;linear_combination -h⟩
  · exact fun _ _ _ => no_norm (by decide : Nat.Prime 7) (by decide +kernel) h7 hl
  · exact fun _ _ => family_forced (m:=5) ⟨by decide,rfl⟩ (by decide) hk k5

end ThreeCubesResearch.InertSymbol
