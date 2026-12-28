import Dec27IDSecantSelect

/-! A full progression giving both residue conditions on the abscissas
and the split norm at the prime pair sum. -/
namespace ThreeCubesResearch.ID.Secant
open GUCone.Approx

variable {p : ℕ} {a c d V : ℤ}

structure Aligned (a c d V : ℤ) : Prop where
  odd : Odd V
  left : V ≡ 3*a^4 [ZMOD 9*a^3]
  right : V ≡ 2 [ZMOD c^3]
  norm : d∣3*V^2-6*V+4

theorem odd_coprime (ho : Odd V) : IsCoprime V 2 := by
  obtain ⟨v,hv⟩ := ho
  exact ⟨1,-v,by omega⟩

theorem period (h : Aligned a c d V) (t : ℤ) :
    Aligned a c d (V+18*(a*c)^3*d*t) := by
  constructor
  · have hv := Int.odd_iff.mp h.odd
    rw [Int.odd_iff,show V+18*(a*c)^3*d*t=V+18*((a*c)^3*d*t) by ring]
    omega
  · exact (show V+18*(a*c)^3*d*t ≡ V [ZMOD 9*a^3] from
      Int.modEq_iff_dvd.mpr ⟨-2*c^3*d*t,by ring⟩).trans h.left
  · exact (show V+18*(a*c)^3*d*t ≡ V [ZMOD c^3] from
      Int.modEq_iff_dvd.mpr ⟨-18*a^3*d*t,by ring⟩).trans h.right
  · obtain ⟨s,hs⟩ := h.norm
    exact ⟨s+18*(a*c)^3*t*(6*V+54*(a*c)^3*d*t-6),by linear_combination hs⟩

theorem progression (hc : IsCoprime (3*a) c) (ho : Odd (a*c))
    (pp : p.Prime) (hd : Chosen a c p) :
    ∃ V : ℤ, ∀ t : ℤ, Aligned a c p (V+18*(a*c)^3*p*t) := by
  have h₁ : IsCoprime (9*a^3) (c^3) :=
    (show IsCoprime ((3*a)^3) (c^3) from hc.pow_left.pow_right).of_isCoprime_of_dvd_left
      ⟨3,by ring⟩
  have h₂ : IsCoprime (9*a^3*c^3) (p:ℤ) :=
    (show IsCoprime ((3*a*c)^3) (p:ℤ) from hd.unit.pow_left).of_isCoprime_of_dvd_left
      ⟨3,by ring⟩
  have h₃ : IsCoprime (9*a^3*c^3*(p:ℤ)) 2 :=
    odd_coprime (by rw [show 9*a^3*c^3=9*(a*c)^3 by ring]
                    exact ((show Odd (9:ℤ) from ⟨4,rfl⟩).mul ho.pow).mul hd.odd)
  obtain ⟨b,hb,hb'⟩ := crt h₁ (3*a^4) 2
  obtain ⟨v,hv⟩ := root pp hd.split
  obtain ⟨w,hw,hw'⟩ := crt h₂ b v
  obtain ⟨u,hu,hu'⟩ := crt h₃ w 1
  refine ⟨u,fun t => period ?_ t⟩
  have he := (hu.of_dvd (dvd_mul_right _ _)).trans hw
  have hf := (hu.of_dvd (dvd_mul_left _ _)).trans hw'
  refine ⟨Int.odd_iff.mpr hu', (he.of_dvd (dvd_mul_right _ _)).trans hb,
    (he.of_dvd (dvd_mul_left _ _)).trans hb',?_⟩
  obtain ⟨k,hk⟩ := hf.dvd
  obtain ⟨m,hm⟩ := hv
  exact ⟨m-k*(3*v+3*u-6),by linear_combination hm-(3*v+3*u-6)*hk⟩

#print axioms progression

end ThreeCubesResearch.ID.Secant
