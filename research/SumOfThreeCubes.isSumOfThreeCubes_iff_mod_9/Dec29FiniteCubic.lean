import Dec29FiniteSize

/-! A small argument close to a multiple root at high precision solves the integral cubic. -/
namespace ThreeCubesResearch.FiniteLift

def poly (f b c d t : ℤ) := f*t^3+3*b*t^2+3*c*t+d

def dpoly (f b c t : ℤ) := f*t^2+2*b*t+c

variable {D f b c d t u a l : ℤ}

theorem value_size (hf : Small D 9 f) (hb : Small D 9 b) (hc : Small D 9 c)
    (hd : Small D 9 d) (hu : Small D 73 u) : Small D 231 (poly f b c d u) := by
  have h := Small.num hf.ten (by decide : |(3:ℤ)| ≤ 10)
  exact ((((hf.mul (hu.pow 3)).add ((h.mul hb).mul (hu.pow 2))).add
    ((h.mul hc).mul hu)).add hd).mono (by decide)

theorem linear_recover (e : Small D 231 (poly f b c d u))
    (s : Small D 73 u) (h : u ≡ t [ZMOD D^128])
    (v : D^512 ∣ poly f b c d t)
    (aa : Small D 20 a) (ll : Small D 20 l) (na : a ≠ 0)
    (r : D^256 ∣ a*t+l) : poly f b c d u = 0 := by
  have h1 : D^128 ∣ a*u+l :=
    ((h.mul_left a).add (Int.ModEq.refl l)).dvd_iff.mpr
      ((pow_dvd_pow D (by decide : 128≤256)).trans r)
  have eq := ((aa.mul s).add ll).vanish (by decide) h1
  obtain ⟨w,hw⟩ := (pow_dvd_pow D (by decide : 256≤512)).trans v
  obtain ⟨q,hq⟩ := r
  have di : D^256 ∣ a*poly f b c d u := by
    refine ⟨a*w-q*(f*(t^2+t*u+u^2)+3*b*(t+u)+3*c),?_⟩
    unfold poly at *
    linear_combination a*hw - (f*(t^2+t*u+u^2)+3*b*(t+u)+3*c)*(hq-eq)
  exact (mul_eq_zero.mp ((aa.mul e).vanish (by decide) di)).resolve_left na

theorem cubic_recover (hf : Small D 9 f) (hb : Small D 9 b) (hc : Small D 9 c)
    (hd : Small D 9 d) (hu : Small D 73 u) (h : u ≡ t [ZMOD D^128])
    (v : D^512 ∣ poly f b c d t) (r : D^512 ∣ dpoly f b c t) :
    poly f b c d u = 0 := by
  have e := value_size hf hb hc hd hu
  have two := Small.num hf.ten (by decide : |(2:ℤ)| ≤ 10)
  by_cases z : f = 0
  · subst f
    by_cases y : b = 0
    · subst b
      have ce := hc.vanish (by decide : 9 < 512) (by simpa [dpoly] using r)
      subst c
      exact e.vanish (by decide : 231 < 512) (by simpa [poly] using v)
    · apply linear_recover e hu h v ((two.mul hb).mono (by decide)) (hc.mono (by decide)) (mul_ne_zero (by decide) y)
      apply (pow_dvd_pow D (by decide : 256 ≤ 512)).trans
      simpa [dpoly] using r
  by_cases j : f*c-b^2 = 0
  · apply linear_recover e hu h v (hf.mono (by decide)) (hb.mono (by decide)) z
    apply half_square (k:=512) _ (by decide)
    obtain ⟨q,hq⟩ := r
    refine ⟨f*q,?_⟩
    unfold dpoly at hq
    linear_combination f*hq - j
  · apply linear_recover e hu h v (two.mul ((hf.mul hc).sub (hb.pow 2)))
      (((hf.mul hd).sub (hb.mul hc)).mono (by decide)) (mul_ne_zero (by decide) j)
    apply (pow_dvd_pow D (by decide : 256 ≤ 512)).trans
    obtain ⟨x,hx⟩ := v
    obtain ⟨y,hy⟩ := r
    refine ⟨f*x-(f*t+b)*y,?_⟩
    unfold poly at hx
    unfold dpoly at hy
    linear_combination f*hx - (f*t+b)*hy

#print axioms cubic_recover

end ThreeCubesResearch.FiniteLift
