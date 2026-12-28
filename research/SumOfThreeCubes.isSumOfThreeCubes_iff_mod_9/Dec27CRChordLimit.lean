import Dec27CRChordRoot

/-! Divisors at a fixed level for an inverse direction (a/b,-a/b,1). -/
namespace ThreeCubesResearch.CubicReturn.Chord

variable {x y z n s d l a b : ℤ}

theorem divided (hb : b ≠ 0) (hs : s=l*b^2) (he : eqn s d z a b) :
    (z^2-1)=l*a*(3*l*a^3+6*a*z-4*b*d) := by
  apply mul_left_cancel₀ (pow_ne_zero 4 hb)
  unfold eqn at he
  rw [hs] at he
  linear_combination -he

theorem third_dvd (hb : b ≠ 0) (hs : s=l*b^2) (he : eqn s d z a b)
    (hk : 2*b ∣ 3*l*a^2+3*z-1) : b∣3*z^2-1 := by
  have f := divided hb hs he
  obtain ⟨t,ht⟩ := hk
  refine ⟨t+b*t^2-3*l*d*a,?_⟩
  apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
  linear_combination 3*f + (3*l*a^2+3*z+1+2*b*t)*ht

theorem outer_dvd (hn : n=x^3+y^3+z^3) (hs : x+y=l*b^2)
    (hl : l ∣ z^2-1) : l∣n^2-1 := by
  obtain ⟨w,hw⟩ := hl
  let r := b^2*(x^2-x*y+y^2)+z*w
  have e : n-z=l*r := by
    unfold r
    linear_combination hn+(x^2-x*y+y^2)*hs+z*hw
  exact ⟨(n+z)*r+w,by linear_combination (n+z)*e+hw⟩

theorem inner_dvd (hn : n=x^3+y^3+z^3) (hs : x+y=l*b^2)
    (hd : b ∣ 3*z^2-1) : b∣27*n^2-1 := by
  obtain ⟨w,hw⟩ := hd
  let r := l*b*(x^2-x*y+y^2)
  have e : n-z^3=b*r := by
    unfold r
    linear_combination hn+(x^2-x*y+y^2)*hs
  exact ⟨27*(n+z^3)*r+(9*z^4+3*z^2+1)*w,by
    linear_combination 27*(n+z^3)*e+(9*z^4+3*z^2+1)*hw⟩

theorem rational_limit (hb : b ≠ 0) (cp : IsCoprime a b) (hn : n=x^3+y^3+z^3)
    (he : eqn (x+y) (x-y) z a b) :
    ∃ l : ℤ, x+y=l*b^2 ∧ l*a∣z^2-1 ∧ l∣n^2-1 ∧
      (2*b∣3*l*a^2+3*z-1 → b∣27*n^2-1) := by
  obtain ⟨l,hl⟩ := (bound hb cp he).1
  rw [mul_comm] at hl
  have hh : l*a∣z^2-1 := ⟨_,divided hb hl he⟩
  exact ⟨l,hl,hh,outer_dvd hn hl ((dvd_mul_right l a).trans hh),
    fun hk => inner_dvd hn hl (third_dvd hb hl he hk)⟩

#print axioms divided
#print axioms third_dvd
#print axioms outer_dvd
#print axioms inner_dvd
#print axioms rational_limit

end ThreeCubesResearch.CubicReturn.Chord
