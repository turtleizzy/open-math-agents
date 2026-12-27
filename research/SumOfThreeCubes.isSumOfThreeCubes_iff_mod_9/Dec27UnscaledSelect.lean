import Dec27UnscaledAvoid

/-! Primitive binary norms avoiding any fixed polynomial along a progression. -/
namespace ThreeCubesResearch.Unscaled
open Polynomial GUCone.Approx

variable {n m a b H : ℤ} {g : ℤ[X]}

private theorem nonzero (hm : m≠0) (hH : H≠0) (cp : IsCoprime m H) (b : ℤ) :
    ∃ s : ℤ, s≠0 ∧ s ≡ b [ZMOD m] ∧ H∣s := by
  obtain ⟨v,hv,ev⟩ := crt cp b 0
  by_cases z : v=0
  · subst v
    exact ⟨m*H,mul_ne_zero hm hH,(Int.modEq_zero_iff_dvd.mpr
      (dvd_mul_right _ _)).trans hv,dvd_mul_left _ _⟩
  exact ⟨v,z,hv,Int.modEq_zero_iff_dvd.mp ev⟩

theorem primitive (hm : m≠0) (hH : H≠0) (hu : IsCoprime m (bin n a b)) :
    ∃ r s : ℤ, s≠0 ∧ bin n r s ≡ bin n a b [ZMOD m] ∧ IsCoprime (s*H) (bin n r s) := by
  obtain ⟨u,v,he,h₁,h₂⟩ := part m hH
  have nv := right_ne_zero_of_mul (he ▸ hH : u*v≠0)
  obtain ⟨s,ns,es,ds⟩ := nonzero hm nv h₂ b
  obtain ⟨U,V,e,k₁,k₂⟩ := part m ns
  obtain ⟨r,er,rv⟩ := crt k₂ a 1
  have h := bin_congr (n:=n) er es
  have j := coprime_mod h hu
  have hV : s ≡ 0 [ZMOD V] := Int.modEq_zero_iff_dvd.mpr ⟨U,by rw [e,mul_comm]⟩
  have f : IsCoprime V (bin n r s) := by
    apply coprime_mod (bin_congr rv hV)
    simpa [bin] using (isCoprime_one_right : IsCoprime V 1)
  have g : IsCoprime s (bin n r s) := by
    rw [e] at f j ⊢
    exact (k₁ j).mul_left f
  refine ⟨r,s,ns,h,g.mul_left ?_⟩
  rw [he]
  exact (h₁ j).mul_left (coprime_factor g ds)

theorem select (hm : m≠0) (hg : g.eval 0≠0) (hu : IsCoprime m (bin n a b)) (w : ℤ) :
    ∃ r s e j : ℤ, j≠0 ∧ ∀ t : ℤ, j∣t →
      ((poly n r s w e).eval t ≡ bin n a b [ZMOD m]) ∧
      IsCoprime (s*g.eval t) ((poly n r s w e).eval t) := by
  obtain ⟨r,s,hs,h0,co⟩ := primitive hm hg hu
  let G := C s*g
  have G0 : G.eval 0≠0 := by simpa [G] using mul_ne_zero hs hg
  obtain ⟨e,he⟩ := separate G0 n r s w
  have u : IsCoprime (G.eval 0) ((poly n r s w e).eval 0) := by
    rw [eval_poly]
    simpa [G,path] using co
  obtain ⟨j,hj,f⟩ := along G0 u he
  refine ⟨r,s,e,m*j,mul_ne_zero hm hj,fun t ht => ⟨?_,?_⟩⟩
  · have et : t ≡ 0 [ZMOD m] := Int.modEq_zero_iff_dvd.mpr ((dvd_mul_right _ _).trans ht)
    refine Int.ModEq.trans (b:=(poly n r s w e).eval 0) ?_ ?_
    · exact Int.modEq_iff_dvd.mpr (et.dvd.trans (sub_dvd_eval_sub _ _ _))
    rw [eval_poly]
    simpa [path] using h0
  simpa [G] using f t ((dvd_mul_left _ _).trans ht)

#print axioms select
end ThreeCubesResearch.Unscaled
