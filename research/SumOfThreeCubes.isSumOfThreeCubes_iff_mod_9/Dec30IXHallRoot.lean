import Dec30IXHallBezout

/-! Root production and a lift to the square of the modulus. -/
namespace ThreeCubesResearch.IX.Hall

set_option maxHeartbeats 1000000

private theorem step {w a b c u v g : ℤ} (ha : IsCoprime w a)
    (hb : w ∣ b) (hc : w ∣ c) (e : a * g = u*b+v*c) : w ∣ g := by
  apply ha.dvd_of_dvd_mul_left (y := a)
  rw [e]
  exact dvd_add (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_right hc _)

/-- A root of the norm gives a common root of the original equations.
No squarefreeness or primality condition on the modulus is needed. -/
theorem pair {w u : ℤ} (hw : w ∣ W u) (h : IsCoprime w bad) :
    ∃ t : ℤ, w ∣ P t ∧ w ∣ f t - u ∧ IsCoprime w (df t) := by
  unfold bad at h
  have a := h.of_mul_right_left
  have b := a.of_mul_right_left
  have c := b.of_mul_right_left
  have d := c.of_mul_right_left
  have h5 := unit4 h.of_mul_right_right hw
  have h4 := unit3 a.of_mul_right_right hw
  have h3 := unit2 b.of_mul_right_right hw
  have h2 := unit1 c.of_mul_right_right hw
  obtain ⟨i,j,e⟩ := id h5
  let t := -j*residual u
  have hy : w ∣ Y5 u t := by
    refine ⟨i*residual u, ?_⟩
    rw [linear]
    unfold t
    linear_combination -residual u * e
  have y4 := step h5.pow_right
    hy (dvd_mul_of_dvd_right hw (-2)) (prs5 u t)
  have y3 := step h4.pow_right y4 hy (prs4 u t)
  have y2 := step h3.pow_right y3 y4 (prs3 u t)
  have hf := step h2.pow_right y2 y3 (prs2 u t)
  have hp := step d.of_mul_right_left.pow_right hf y2 (prs1 u t)
  exact ⟨t,hp,hf,unit0 d.of_mul_right_right hp⟩

theorem solve {a w : ℤ} (h : IsCoprime w a) (n : ℤ) :
    ∃ t : ℤ, w ∣ n - a * t := by
  obtain ⟨u,v,e⟩ := h
  exact ⟨v*n,u*n,by linear_combination -n*e⟩

private theorem lift_one {t w s n : ℤ} (h : w ∣ n - s * f t)
    (hs : IsCoprime w s) (hf : IsCoprime w (df t)) :
    ∃ r : ℤ, r ≡ t [ZMOD w] ∧ n ≡ s * f r [ZMOD w^2] := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨k,y,hy⟩ := solve (hs.mul_right hf) z
  refine ⟨t+w*k, Int.modEq_iff_dvd.mpr ⟨-k,by ring⟩, ?_⟩
  symm
  apply Int.modEq_iff_dvd.mpr
  refine ⟨y-s*k^2*(40*t^3-30*t^2+54*t-3+
    (40*t^2-20*t+18)*(w*k)+(20*t-5)*(w*k)^2+4*(w*k)^3), ?_⟩
  unfold f df at *
  linear_combination hz + w*hy

theorem modP {a b w : ℤ} (h : a ≡ b [ZMOD w]) : P a ≡ P b [ZMOD w] := by
  unfold P
  gcongr

theorem modf {a b w : ℤ} (h : a ≡ b [ZMOD w]) : f a ≡ f b [ZMOD w] := by
  unfold f
  gcongr

theorem modQ {a b w : ℤ} (h : a ≡ b [ZMOD w]) : Q a ≡ Q b [ZMOD w] := by
  unfold Q
  gcongr

theorem paired_lift {w u s n : ℤ} (hw : w ∣ W u) (h : IsCoprime w bad)
    (hs : IsCoprime w s) (hu : w ∣ n - s*u) :
    ∃ r : ℤ, w ∣ P r ∧ n ≡ s * f r [ZMOD w^2] := by
  obtain ⟨t,hp,ht,hf⟩ := pair hw h
  have eq : w ∣ n - s * f t := by
    rw [show n-s*f t=n-s*u-s*(f t-u) by ring]
    exact dvd_sub hu (dvd_mul_of_dvd_right ht _)
  obtain ⟨r,hr,he⟩ := lift_one eq hs hf
  exact ⟨r, (modP hr).dvd_iff.mpr hp,he⟩

#print axioms pair
#print axioms paired_lift

end ThreeCubesResearch.IX.Hall
