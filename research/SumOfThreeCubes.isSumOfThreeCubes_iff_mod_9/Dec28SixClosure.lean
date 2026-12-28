import Dec28SixPair
import Dec28SixPrimitive

/-! An exact criterion for primitive congruence coverage on a single integral plane. -/
namespace ThreeCubesResearch.Sixth

variable {n j : ℤ}

def Covers (n j : ℤ) : Prop :=
  ∀ M : ℕ, 0<M → ∀ H : ℤ, ∃ c d : ℤ, H<c ∧ H<d ∧ IsCoprime c d ∧
    bin n j c d ≡ n [ZMOD M] ∧
    Compress.Primitive (A n j*d-c*B n j^2) (-A n j*d-c*B n j^2) (B n j*d+c*A n j^2)

theorem covers_iff (n j : ℤ) : Covers n j ↔ Good n := by
  constructor
  · intro h
    apply (local_iff n j).mp
    intro p hp k
    obtain ⟨c,d,_,_,cp,he,_⟩ := h (p^(k+1)) (pow_pos hp.pos _) 0
    rw [Nat.cast_pow] at he
    exact ⟨c,d,he.of_dvd (pow_dvd_pow _ (by omega)),fun u =>
      unit_pair hp cp u (he.of_dvd (dvd_pow_self _ (by omega)))⟩
  intro h M hm H
  obtain ⟨_,_,r⟩ := simultaneous (j:=j) h M hm.ne'
  obtain ⟨c,d,hc,hd,g,cp⟩ := r.large (by exact_mod_cast hm) H
  exact ⟨c,d,hc,hd,cp,g.eq,primitive cp⟩

theorem exact_needs (h : ∃ c d, IsCoprime c d ∧ bin n j c d=n) : Good n := by
  obtain ⟨c,d,h,e⟩ := h
  apply (local_iff n j).mp
  intro p hp k
  exact ⟨c,d,by rw [e],fun hn => unit_pair hp h hn (by rw [e])⟩

theorem excluded (j : ℤ) : ¬ Covers 21 j := by
  intro h
  have e := ((covers_iff 21 j).mp h).2.2.2 7 (by decide) (by decide) (by decide)
  exact (by decide : ¬∃ x : ZMod 7, x^3=2) e

#print axioms covers_iff
#print axioms exact_needs

end ThreeCubesResearch.Sixth
