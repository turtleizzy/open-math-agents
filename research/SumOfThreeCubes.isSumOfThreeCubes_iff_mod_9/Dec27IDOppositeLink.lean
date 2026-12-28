import Dec27IDOppositeBound

/-! Arithmetic of a scaled input. The ratio (m+2)/s is b/a in lowest terms. -/
namespace ThreeCubesResearch.ID.Opposite.Height

structure Link (N S E C a b : ℤ) : Prop where
  ha : 0<a
  hb : b≠0
  hs : S≠0
  cop : IsCoprime a b
  source : 4*N=S^3-S*E^2+4*C^3
  shift : 4*b*(S^3-N-2*C^3)=a*(9*S^2-E^2)

private theorem dne {S E : ℤ} (hs : S≠0) : 3*S^2-E^2≠0 := by
  intro h
  obtain ⟨e,rfl⟩ := Int.prime_three.dvd_of_dvd_pow
    (show (3:ℤ)∣E^2 from ⟨S^2,by linear_combination -h⟩)
  obtain ⟨a,rfl⟩ := Int.prime_three.dvd_of_dvd_pow
    (show (3:ℤ)∣S^2 from ⟨e^2,mul_left_cancel₀ (by decide : (3:ℤ)≠0)
      (by linear_combination h)⟩)
  exact dne (S:=a) (E:=e) (by omega)
    (mul_left_cancel₀ (by decide : (9:ℤ)≠0) (by linear_combination h))
termination_by S.natAbs
decreasing_by omega

variable {N S E C a b g : ℤ}

theorem Link.row (h : Link N S E C a b) : Row N a b S (3*S^2-E^2) := by
  refine ⟨h.hb,dne h.hs,?_⟩
  linear_combination h.shift-2*b*h.source

theorem Link.divisor (h : Link N S E C a b) (hg : a∣g*S) : a∣12*g*N := by
  have ht : a∣4*(S^3-N-2*C^3) := h.cop.dvd_of_dvd_mul_left
    ⟨9*S^2-E^2,by linear_combination h.shift⟩
  obtain ⟨u,hu⟩ := hg
  obtain ⟨v,hv⟩ := ht
  exact ⟨u*(6*S^2-2*E^2)-g*v,
    by linear_combination (6*S^2-2*E^2)*hu-g*hv+2*g*h.source⟩

theorem Link.singular (h : Link N S E C a b) (hk : K a b S (3*S^2-E^2)=0) :
    a^2*S+4*b^2*N=0 ∧ a^2*C^3=N*(a^2+3*a*b*S-2*b^2*S^2) := by
  have hi := h.row.first
  rw [hk,mul_zero] at hi
  unfold K at hk
  have he : a^2*S+4*b^2*N=0 := by
    apply mul_left_cancel₀ (by decide : (6:ℤ)≠0)
    linear_combination -a*hk-2*b*hi
  refine ⟨he,?_⟩
  apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
  linear_combination 2*S^2*he+a*S*hi-a^2*h.source

#print axioms Link.row
#print axioms Link.divisor
#print axioms Link.singular

end ThreeCubesResearch.ID.Opposite.Height
