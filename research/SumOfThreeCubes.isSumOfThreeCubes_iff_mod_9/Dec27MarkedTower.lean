import Dec27MarkedTaylor

/-! One quartic has integer roots modulo all powers of the chosen modulus. -/
namespace ThreeCubesResearch.MarkedShift
open Filter

variable {n m M g b l d h : ℤ}

def Allowed (n M : ℤ) : Prop :=
  3∣M → n%9≠0 ∧ n%9≠4 ∧ n%9≠5

private theorem choose_scale (hc : Allowed n M) :
    ∃ h r : ℤ, 0 < h ∧ smoothBound=h*r ∧ IsCoprime M r ∧ Can n (12*h^2*M) := by
  by_cases e : 3∣M
  · exact ⟨smoothBound,1,by decide,by ring,isCoprime_one_right,fun _ => hc e⟩
  have co := ((show Prime (3:ℤ) by decide).coprime_iff_not_dvd.mpr e).symm
  refine ⟨512,3^6,by norm_num,by decide,co.pow_right,?_⟩
  intro h
  norm_num at h
  omega

def Tower (n M g b l d : ℤ) : Prop :=
  ∀ k : ℕ, ∃ u : ℤ, M^k ≤ u ∧ u < 13*M^k ∧
    HitRow n (M^k) (X g b l d u) (C g b l u) (W g b l d u) (J12 g b l d u)

theorem tower_of_seed {r : ℤ} (hM : 0 < M) (hr : smoothBound=h*r)
    (cr : IsCoprime M r) (seed : Seed n (12*h^2*M) g b l d)
    (smooth : ∃ w : ℤ, w*Der g b l d ≡ smoothBound [ZMOD 12*h^2*M]) :
    Tower n M g b l d := by
  obtain ⟨w,hw⟩ := smooth
  obtain ⟨i,hi⟩ := solve_linear cr 1
  have ha : (i*w)*Der g b l d ≡ h [ZMOD h*M] := by
    rw [mul_assoc]
    refine ((hw.of_dvd (show h*M ∣ 12*h^2*M from ⟨12*h,by ring⟩)).mul_left i).trans ?_
    rw [hr,Int.modEq_iff_dvd]
    rw [show h-i*(h*r) = h*(1-i*r) by ring]
    exact mul_dvd_mul_left h hi
  intro k
  obtain ⟨u,hl,hu,hj⟩ := (taylor g b l d).reduce hM ha (mark seed (dvd_zero _)) k
  exact ⟨u,hl,hu,family_of_dvd seed.1 hj⟩

theorem towers (hM : 0 < M) (hc : Allowed n M) (s : Bool)
    {L U : ℝ} (hl : 0 < L) (hu : L < U) :
    ∀ᶠ p : ℕ in atTop, ∃ g b l d : ℤ,
      L*p < (g:ℝ) ∧ (g:ℝ) < U*p ∧ IsCoprime (12*M) g ∧
      n=b^3+g*l ∧ Tower n M g b l d ∧
      (if s then 0 < P g b d else P g b d < 0) := by
  obtain ⟨h,r,ph,hr,cr,can⟩ := choose_scale hc
  have pM : 0 < 12*h^2*M := by positivity
  have dM : 3∣12*h^2*M := ⟨4*h^2*M,by ring⟩
  filter_upwards [seeds pM dM can s hl hu] with p hp
  obtain ⟨g,b,l,d,gl,gu,cg,h0,smooth,sg⟩ := hp
  have cg' : IsCoprime (12*M) g :=
    cg.of_mul_left_left.of_mul_left_left.mul_left cg.of_mul_left_right
  exact ⟨g,b,l,d,gl,gu,cg',h0.1,tower_of_seed hM hr cr h0 smooth,sg⟩

#print axioms towers
end ThreeCubesResearch.MarkedShift
