import Dec27IDTotalAny

/-! Coprimality of L and M suffices for the exact law on every mark. -/
namespace ThreeCubesResearch.ID.TotalDen

open RyleySquareDenominator

private theorem split {l m : ℕ} (co : l.Coprime m)
    {u v : ℚ} {a b c : ℤ}
    (ha : (l:ℚ)*u=a) (hb : (m:ℚ)*v=b) (hc : u+v=c) :
    ∃ r s : ℤ, u=r ∧ v=s := by
  obtain ⟨i,j,hi⟩ : IsCoprime (l:ℤ) m :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using co)
  have e : (i:ℚ)*l+j*m=1 := by exact_mod_cast hi
  refine ⟨i*a+j*(m*c-b),i*(l*c-a)+j*b,?_,?_⟩ <;> push_cast
  · linear_combination (i:ℚ)*ha - (j:ℚ)*hb + (j:ℚ)*m*hc - u*e
  · linear_combination -(i:ℚ)*ha + (j:ℚ)*hb + (i:ℚ)*l*hc - v*e

theorem every {x y z a b c : ℚ} {d l m : ℕ} {n : ℤ}
    (co : l.Coprime m) (he : x^3+y^3+z^3=n) (hf : a^3+b^3+c^3=n)
    (hs : x+y+z=a+b+c) (hu : b+c=(d:ℚ)*l*(y+z))
    (hv : a+c=(d:ℚ)*m*(x+z)) (hw : x+y=(d:ℚ)^2*l*m*(a+b)) :
    commonDen a b c=commonDen x y z / (commonDen x y z).gcd d := by
  have hm : 0 < commonDen x y z :=
    Nat.lcm_pos x.den_pos (Nat.lcm_pos y.den_pos z.den_pos)
  have h (k : ℕ) : commonDen a b c∣k ↔
      commonDen x y z / (commonDen x y z).gcd d ∣ k := by
    rw [gcd_clear _ _ _ hm,complements he]
    push_cast
    constructor
    · intro h0
      obtain ⟨a',b',c',ha,hb,hc⟩ := (denominator _ _ _ _).mp h0
      push_cast at ha hb hc
      apply split (a:=b'+c') (b:=a'+c')
        (c:=(d:ℤ)*(2*(a'+b'+c')-(d:ℤ)^2*l*m*(a'+b'))) co
      · push_cast
        linear_combination hb+hc-(k:ℚ)*hu
      · push_cast
        linear_combination ha+hc-(k:ℚ)*hv
      · push_cast
        linear_combination 2*(d:ℚ)*k*hs-(d:ℚ)*k*hw+2*(d:ℚ)*(ha+hb+hc)-
          (d:ℚ)^3*l*m*(ha+hb)
    · rintro ⟨r,s,hr,hs'⟩
      apply (complements hf k).mpr
      refine ⟨(l:ℤ)*r,(m:ℤ)*s,?_,?_⟩ <;> push_cast
      · linear_combination (k:ℚ)*hu+(l:ℚ)*hr
      · linear_combination (k:ℚ)*hv+(m:ℚ)*hs'
  exact Nat.dvd_antisymm ((h _).mpr dvd_rfl) ((h _).mp dvd_rfl)

#print axioms every
end ThreeCubesResearch.ID.TotalDen
