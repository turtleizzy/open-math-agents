import Dec29FXRecOrbit

/-! A chain of arbitrary prescribed minimum length ending at signs
and beginning at a point with L divisible by three. -/

namespace ThreeCubesResearch.FX.Rec

theorem three_cases (x : F3) : x=0 ∨ x=1 ∨ x= -1 := by
  have h : ∀ y : F3, y=0 ∨ y=1 ∨ y= -1 := by decide
  exact h x

theorem sign {x : F3} (hx : x ≠ 0) : ∃ a : ℤ, |a|=1 ∧ (a:F3)=x := by
  rcases three_cases x with d|d|d
  · exact (hx d).elim
  · exact ⟨1,by decide,by rw [d];simp⟩
  · exact ⟨-1,by decide,by rw [d];simp⟩

theorem reference (n : ℤ) : ∃ P, Reference n P := by
  have h (a b : ℤ) (ha : |a|=1) (hb : |b|=1) (z : (a:F3)^3+(b:F3)^3=(n:F3)) :
      Reference n (finish (param n 0) a b) := by
    refine ⟨(finish_ok _ ha hb).on,?_,?_⟩
    · have both (x : ℤ) (u : |x|=1) : (x:F3) ≠ 0 := by
        rcases Int.isUnit_iff.mp (Int.isUnit_iff_abs_eq.mpr u) with l|l <;> simp [l]
      exact ⟨both _ ha,both _ hb⟩
    · simp at z
      simp [Point.red,finish,param,z]
  rcases three_cases (n:F3) with u|u|u
  · exact ⟨_,h 1 (-1) (by decide) (by decide) (by rw [u];decide)⟩
  · exact ⟨_,h (-1) (-1) (by decide) (by decide) (by rw [u];decide)⟩
  · exact ⟨_,h 1 1 (by decide) (by decide) (by rw [u];decide)⟩

theorem chosen {n : ℤ} (hn : 1 < |n|) (N : ℕ) :
    ∃ k > N, ∃ P Q, Reaches n P k Q ∧ |Q.x|=1 ∧ |Q.y|=1 ∧ 3 ∣ P.l := by
  obtain ⟨R,r⟩ := reference n
  obtain ⟨k,hk,w⟩ := repeat_units r N
  obtain ⟨x,hx,gx⟩ := sign w.1
  obtain ⟨y,hy,gy⟩ := sign w.2
  obtain ⟨P,p⟩ := from_signs hn hx hy k
  have init : (param n 0).On P := (p.prim 0 (by omega)).on
  have e : (orbit n R k).red=(orbit n P k).red := by
    apply same_l (Coef.red_on (orbit_on r.on k)) (Coef.red_on (orbit_on init k)) w.1 w.2
    · rw [p.endpt];exact gx.symm
    · rw [p.endpt];exact gy.symm
  have q := reference_inj r init k e
  refine ⟨k,hk,P,_,p,hx,hy,?_⟩
  have t : (P.l:F3)=0 := (congrArg Point.l q).symm.trans r.div
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp t

theorem large_cubic {n : ℤ} (hn : 1 < |n|) (H : ℤ) :
    ∃ a u Y : ℤ, H ≤ |a| ∧ |a|^5 ≤ |u|^2 ∧
      n=a^3+u^3+3*a*u*Y ∧ IsCoprime n a ∧ IsCoprime n u := by
  obtain ⟨k,hk,P,Q,h,x,y,⟨z,hz⟩⟩ := chosen hn (H.natAbs+20)
  cases k with
  | zero => omega
  | succ k =>
    have m := (param_growth hn k).1.2
    have a := lower_first hn h x y (by omega) (by omega)
    have p : Primitive ⟨1,n⟩ P := h.prim 0 (by omega)
    have e := p.on
    simp only [Coef.On] at e
    rw [hz] at e
    refine ⟨P.y,P.x,-z,by omega,a.2,?_,p.y,p.x⟩
    linear_combination -e

#print axioms reference
#print axioms chosen
#print axioms large_cubic

end ThreeCubesResearch.FX.Rec
