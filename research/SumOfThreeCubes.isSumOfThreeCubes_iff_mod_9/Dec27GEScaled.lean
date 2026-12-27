import Dec27GERows

/-! Binary norm rows with a freely chosen nonzero cofactor. -/
namespace ThreeCubesResearch.Dec27GE

variable {a b d l n x x₀ y₀ M v s : ℤ}

theorem scaled_norm (hd : s*d = a^3 - n*b^3) (hs : IsCoprime b s)
    (hi : b ∣ l*a^2 - s) :
    IsCoprime d b ∧ ∃ x : ℤ, b*x = a-l*d ∧ d ∣ n-x^3 := by
  obtain ⟨t,ht⟩ := hi
  have hc : IsCoprime d b := by
    have hab : IsCoprime a b := by
      obtain ⟨u,v,h⟩ := hs
      exact ⟨v*l*a,u-v*t,by linear_combination h + v*ht⟩
    obtain ⟨u,v,h⟩ := (hab.pow_left (m := 3))
    exact ⟨u*s,v+u*n*b^2,by linear_combination h + u*hd⟩
  have hbx : b ∣ a-l*d := by
    apply hs.dvd_of_dvd_mul_left
    exact ⟨l*n*b^2-a*t,by linear_combination -l*hd - a*ht⟩
  obtain ⟨x,hx⟩ := hbx
  refine ⟨hc,x,hx.symm,hc.pow_right.dvd_of_dvd_mul_left (y := b^3) ?_⟩
  refine ⟨-s+l*(a^2+a*(b*x)+(b*x)^2),?_⟩
  linear_combination hd + (a^2+a*(b*x)+(b*x)^2)*hx

theorem scaled_row (hd : s*d = a^3 - n*b^3) (hs : IsCoprime b s)
    (hi : b ∣ l*a^2 - s) (hb : IsCoprime (3*M) b) (hc : IsCoprime d (3*M))
    (hm : b*x₀ ≡ a-l*d [ZMOD 3*M])
    (hy : n ≡ x₀^3 + y₀^3 + (d-y₀)^3 [ZMOD 3*M]) :
    ∃ x v : ℤ, b*x = a-l*d ∧ x₀ ≡ x [ZMOD 3*M] ∧ Row n x d v ∧
      ∀ y : ℤ, y₀ ≡ y [ZMOD M] → ∃ j : ℤ, M ∣ j ∧
        v + 4*j = (2*y-d)^2 ∧ x^3 + y^3 + (d-y)^3 = n + 3*d*j := by
  obtain ⟨_,x,hx,hd'⟩ := scaled_norm hd hs hi
  have hxx : x₀ ≡ x [ZMOD 3*M] := by
    apply Int.modEq_iff_dvd.mpr
    apply hb.dvd_of_dvd_mul_left
    rw [mul_sub, hx]
    exact hm.dvd
  have hxy := hy.trans (((hxx.pow 3).add_right (y₀^3)).add_right ((d-y₀)^3))
  obtain ⟨v,hr,hv⟩ := progression_row hd' hc hxy
  exact ⟨x,v,hx,hxx,hr,hv⟩

theorem scaled_unique {a' b' l' : ℤ} (hb : b ≠ 0) (hns : s ≠ 0)
    (hd : s*d = a^3 - n*b^3) (hd' : s*d = a'^3 - n*b'^3)
    (hx : b*x = a-l*d) (hx' : b'*x = a'-l'*d)
    (hs : |a*b'-a'*b| < d) : a = a' ∧ b = b' := by
  have he : a*b' = a'*b := by
    apply sub_eq_zero.mp
    apply Int.eq_zero_of_abs_lt_dvd _ hs
    exact ⟨l*b'-l'*b, by linear_combination b*hx' - b'*hx⟩
  have hpos := (abs_nonneg _).trans_lt hs
  have he' : b = b' := by
    apply (show Odd 3 from ⟨1,rfl⟩).pow_injective
    apply mul_left_cancel₀ (mul_ne_zero hns hpos.ne')
    linear_combination b^3 * hd' - b'^3 * hd - congrArg (fun t : ℤ ↦ t^3) he
  exact ⟨mul_right_cancel₀ hb (by rwa [← he'] at he), he'⟩

#print axioms scaled_norm
#print axioms scaled_row
#print axioms scaled_unique

end ThreeCubesResearch.Dec27GE
