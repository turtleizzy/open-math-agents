import Dec27FourNine

/-! The obstruction at 3 persists on the entire quadratic cone of
directions. It is independent of the choice of the integral lattice. -/
namespace ThreeCubesResearch.RaySufficiency.HesseLine

private theorem small_square : ∀ a b w : ZMod 3, a*b*(-a-b)=0 →
    (a+b)^2+8*(a-b)^2=w^2 → w=0 := by decide

theorem square_nine {a b S w n : ℤ}
    (e : n=S^3-3*(a*b)*(2*S-a-b))
    (ew : (a+b)^2+8*(a-b)^2=w^2) (h : 9 ∣ n) : 27 ∣ n := by
  have h3 : (3:ℤ) ∣ S^3 := by rw [e,mul_assoc 3] at h;omega
  obtain ⟨r,hr⟩ := Int.prime_three.dvd_of_dvd_pow h3
  have hp : (3:ℤ) ∣ a*b*(2*S-a-b) := by
    rw [e,hr] at h
    rw [hr]
    rw [mul_pow] at h
    rw [mul_assoc 3] at h
    omega
  have hw : (3:ℤ) ∣ w := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hp
    have hs := congrArg (Int.cast : ℤ → ZMod 3) ew
    rw [hr] at he
    push_cast at he hs
    refine small_square a b w ?_ hs
    rw [show (3:ZMod 3)=0 by decide,zero_mul,mul_zero,zero_sub] at he
    exact he
  obtain ⟨d,hd⟩ := hw
  have hab : 9 ∣ a*b := by
    rw [hd] at ew
    ring_nf at ew
    omega
  obtain ⟨q,hq⟩ := hab
  rw [e,hr,hq]
  exact ⟨r^3-q*(2*(3*r)-a-b),by ring⟩

theorem cone_nine {x y z w : ℤ} (h : 9 ∣ x^3+y^3+z^3)
    (hw : (x+y+2*z)^2+8*(x-y)^2=w^2) : 27 ∣ x^3+y^3+z^3 :=
  square_nine (S:=x+y+z) (a:=x+z) (b:=y+z) (w:=w) (by ring)
    (by linear_combination hw) h

#print axioms cone_nine
end ThreeCubesResearch.RaySufficiency.HesseLine
