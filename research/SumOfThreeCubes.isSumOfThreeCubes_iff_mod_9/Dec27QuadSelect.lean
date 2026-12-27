import Dec27QuadSextic

/-! Nonsquare discriminants for pencils of cubics. -/
namespace ThreeCubesResearch.CubicStep.Quad
open Polynomial
noncomputable section

variable {p : ℕ} [Fact p.Prime] {a b c : ZMod p}

theorem small (hp : 500<p) : (2:ZMod p)≠0 ∧ (3:ZMod p)≠0 := by
  have h (n : ℕ) (hn : n≠0) (hn' : n<p) : (n:ZMod p)≠0 := by
    intro e
    exact Nat.not_le_of_gt hn' (Nat.le_of_dvd (by omega) ((CharP.cast_eq_zero_iff _ p _).mp e))
  exact ⟨by simpa using h 2 (by decide) (by omega),by simpa using h 3 (by decide) (by omega)⟩

theorem select (hp : 500<p) (hd : b^2-4*a*c≠0) (hc : a≠0 ∨ c≠0)
    (bad : Finset (ZMod p)) (hb : bad.card≤6) :
    ∃ u : ZMod p, u ∉ bad ∧ ¬IsSquare (-27*(a*u^6+b*u^3+c)) := by
  let E := AlgebraicClosure (ZMod p)
  let ι := algebraMap (ZMod p) E
  obtain ⟨h2,h3⟩ := small hp
  have h27 : (-27:ZMod p)≠0 := by
    rw [show (-27:ZMod p)= -(3^3) by ring]
    exact neg_ne_zero.mpr (pow_ne_zero _ h3)
  let A := -27*a
  let B := -27*b
  let D := -27*c
  have e : B^2-4*A*D ≠ 0 := by
    rw [show B^2-4*A*D=(-27)^2*(b^2-4*a*c) by unfold A B D;ring]
    exact mul_ne_zero (pow_ne_zero _ h27) hd
  have d : A≠0 ∨ D≠0 := hc.imp (mul_ne_zero h27) (mul_ne_zero h27)
  have h2e : (2:E)≠0 := by simpa only [map_pow,map_sub,map_mul,map_ofNat] using (map_ne_zero ι).mpr h2
  have h3e : (3:E)≠0 := by simpa only [map_pow,map_sub,map_mul,map_ofNat] using (map_ne_zero ι).mpr h3
  have he : ι B^2-4*ι A*ι D≠0 := by simpa only [map_pow,map_sub,map_mul,map_ofNat] using (map_ne_zero ι).mpr e
  obtain ⟨x,hx⟩ := sext_one h2e h3e he (d.imp (map_ne_zero ι).mpr (map_ne_zero ι).mpr)
  have hx' : rootMultiplicity x ((sext A B D).map ι)=1 := by
    simpa [sext] using hx
  obtain ⟨u,hu,z⟩ := outside ι hp (sext A B D) (sext_deg _ _ _) x hx' bad hb
  rw [sext_eval,show A*u^6+B*u^3+D= -27*(a*u^6+b*u^3+c) by unfold A B D;ring] at z
  exact ⟨u,hu,z⟩

theorem leading (a b : ZMod p) : sext (-1:ZMod p) a b ≠ 0 := by
  intro e
  have i := congrArg (fun P => Polynomial.coeff P 6) e
  simp [sext,coeff_X_pow] at i

#print axioms select
end
end ThreeCubesResearch.CubicStep.Quad
