import Dec27IDTraceGain

/-! Exact denominator criterion for a circulant transformation preserving
    the coordinate sum. -/
namespace ThreeCubesResearch.IDTraceNorm

variable {x y z a b c h n S : ℤ}

def act (a b c x y z : ℤ) := a*x+b*y+c*z

theorem norm_mul (a b c x y z : ℤ) :
    Q (act a b c x y z) (act a b c y z x) (act a b c z x y)=Q a b c*Q x y z := by
  unfold act Q
  ring

theorem Source.unit (s : Source x y z n S h)
    (hs : a+b+c=1) (h₁ : h∣act a b c x y z)
    (h₂ : h∣act a b c y z x) (h₃ : h∣act a b c z x y) :
    IsCoprime h (Q x y z) := by
  obtain ⟨u,hu⟩ := h₁
  obtain ⟨v,hv⟩ := h₂
  obtain ⟨w,hw⟩ := h₃
  have e : Q a b c*Q x y z=h^2*Q u v w := by
    rw [←norm_mul,hu,hv,hw]
    unfold Q
    ring
  have b₁ : Q a b c=1-3*T a b c := by
    rw [show Q a b c=(a+b+c)^2-3*T a b c by unfold Q T; ring,hs,one_pow]
  have ht : ¬(3:ℤ)∣h := by
    intro g
    have hf := (pow_dvd_pow_of_dvd g 2).trans (s.factor e)
    rw [b₁] at hf
    omega
  apply isCoprime_of_prime_dvd (fun h => s.pos.ne' h.1)
  intro p hp ph pq
  have t : p∣3*T x y z := by
    rw [show 3*T x y z=(h*S)^2-Q x y z by rw [←s.sum]; unfold T Q; ring]
    exact dvd_sub (dvd_pow (dvd_mul_of_dvd_left ph _) (by decide)) pq
  rcases hp.dvd_or_dvd t with h₃|ht'
  · have ad := hp.irreducible.associated_of_dvd Int.prime_three.irreducible h₃
    exact ht (ad.symm.dvd.trans ph)
  · exact hp.not_isUnit (s.prime.isUnit_of_dvd' ph ht')

theorem Source.clear (s : Source x y z n S h) (hs : a+b+c=1) :
    (h∣act a b c x y z ∧ h∣act a b c y z x ∧ h∣act a b c z x y) ↔
      h∣a-c ∧ h∣b-c := by
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    have hc := s.unit hs h₁ h₂ h₃
    obtain ⟨u,hu⟩ := h₁
    obtain ⟨v,hv⟩ := h₂
    obtain ⟨w,hw⟩ := h₃
    unfold act at hu hv hw
    constructor
    · apply hc.dvd_of_dvd_mul_right
      refine ⟨(x-z)*u+(y-x)*v+(z-y)*w,?_⟩
      unfold Q
      linear_combination (x-z)*hu+(y-x)*hv+(z-y)*hw
    · apply hc.dvd_of_dvd_mul_right
      refine ⟨(y-z)*u+(z-x)*v+(x-y)*w,?_⟩
      unfold Q
      linear_combination (y-z)*hu+(z-x)*hv+(x-y)*hw
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    refine ⟨⟨c*S+u*x+v*y,?_⟩,⟨c*S+u*y+v*z,?_⟩,⟨c*S+u*z+v*x,?_⟩⟩
    · unfold act; linear_combination c*s.sum+x*hu+y*hv
    · unfold act; linear_combination c*s.sum+y*hu+z*hv
    · unfold act; linear_combination c*s.sum+z*hu+x*hv

#print axioms Source.clear
end ThreeCubesResearch.IDTraceNorm
