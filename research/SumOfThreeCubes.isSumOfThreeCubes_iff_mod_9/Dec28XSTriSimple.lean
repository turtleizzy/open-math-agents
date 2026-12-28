import Dec28XSTriDigits

/-! Centered representatives for simple and ramified cubic lifts. -/
namespace ThreeCubesResearch.XS.Tri

theorem balanced (s : ℤ) (k : ℕ) :
    ∃ x : ℤ, 2*|x|<3^k ∧ x ≡ s [ZMOD (3:ℤ)^k] := by
  obtain ⟨b,e⟩ := Branch.center_spec s (pow_pos (by decide : (0:ℤ)<3) k)
  obtain ⟨t,ht⟩ : Odd ((3:ℤ)^k) := (show Odd (3:ℤ) from ⟨1,by decide⟩).pow
  exact ⟨_,by omega,e⟩

theorem simple {a b c d : ℤ} (r : ℤ) (root : 3∣a*r^3+b*r^2+c*r+d)
    (unit : ¬3∣2*b*r+c) {k : ℕ} (hk : 0<k) :
    ∃ x : ℤ, 2*|x|<3^k ∧ (3:ℤ)∣x-r ∧ (3:ℤ)^k∣a*x^3+b*x^2+c*x+d := by
  let f := fun x : ℤ => a*(r+3*x)^3+b*(r+3*x)^2+c*(r+3*x)+d
  have inc (x y : ℤ) : ∃ q : ℤ, f (x+y)=f x+3*y*(2*b*r+c+(3:ℕ)*q) := by
    refine ⟨a*((r+3*x)^2+3*y*(r+3*x)+3*y^2)+b*(2*x+y),?_⟩
    unfold f
    push_cast
    ring
  have nz : ((2*b*r+c:ℤ):ZMod 3)≠0 := fun e =>
    unit ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp e)
  obtain ⟨u,hu⟩ := CubicReturn.Line.affine_lift 3 3 (2*b*r+c) f nz (by simpa [f] using root) inc k
  obtain ⟨x,hx,ex⟩ := balanced (r+3*u) k
  refine ⟨x,hx,?_,?_⟩
  · have e : x ≡ r+3*u [ZMOD 3] := ex.of_dvd (dvd_pow_self 3 hk.ne')
    have := e.dvd
    omega
  · have g : a*x^3+b*x^2+c*x+d ≡ f u [ZMOD (3:ℤ)^k] :=
      ((((ex.pow 3).mul_left a).add ((ex.pow 2).mul_left b)).add (ex.mul_left c)).add_right d
    have e : (3:ℤ)^k∣f u := (dvd_mul_left _ (3:ℤ)).trans (by simpa using hu)
    simpa using dvd_add g.symm.dvd e

theorem ramified {a n : ℤ} (r : ℤ) (root : 9∣a*r^3-n) (unit : ¬3∣a*r^2) (k : ℕ) :
    ∃ x : ℤ, 2*|x|<3^k ∧ (3:ℤ)^k∣a*x^3-n := by
  obtain ⟨u,hu⟩ := CubicReturn.Line.cube_three a n r unit root k
  obtain ⟨x,hx,e⟩ := balanced u k
  exact ⟨x,hx,((Int.modEq_iff_dvd.mpr hu).trans ((e.pow 3).mul_left a).symm).dvd⟩

theorem unit_sq {b : ℤ} (h : ¬3∣b) : 3∣b^2-1 := by
  rcases (by omega : 3∣b-1 ∨ 3∣b+1) with p|p
  · rw [show b^2-1=(b-1)*(b+1) by ring]
    exact dvd_mul_of_dvd_left p _
  · rw [show b^2-1=(b-1)*(b+1) by ring]
    exact dvd_mul_of_dvd_right p _

theorem unit_mul {a b : ℤ} (ha : ¬3∣a) (hb : ¬3∣b) : ¬3∣a*b := by
  intro e
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (a*b) 3).mpr e
  rw [Int.cast_mul,mul_eq_zero] at h
  exact h.elim (fun p => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp p))
    (fun p => hb ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp p))

#print axioms simple
#print axioms ramified
end ThreeCubesResearch.XS.Tri
