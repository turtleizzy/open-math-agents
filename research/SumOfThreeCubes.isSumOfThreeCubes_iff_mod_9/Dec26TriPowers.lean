import Dec26TriRotate

/-! A geometric progression of target sums for every admissible level,
with the sign chosen once. -/
namespace ThreeCubesResearch.TriLift
open NormGrid EisensteinResidual QuadraticAlgebra NormLift

theorem roots {m n : ℤ} (hm : IsCoprime 3 m) (hn : IsCoprime n m)
    (h : ∃ w : ℤ, m ∣ n-w^3) (i : ℕ) : ∃ w : ℤ, m^i ∣ n-w^3 := by
  have lift (j : ℕ) : ∃ w : ℤ, m^(j+1) ∣ n-w^3 := by
    induction j with
    | zero => simpa using h
    | succ j ih =>
      obtain ⟨w,⟨d,hd⟩⟩ := ih
      have hn' : IsCoprime (w^3+m*(m^j*d)) m := by
        rw [show w^3+m*(m^j*d)=n by rw [pow_succ' m j] at hd; linear_combination -hd]
        exact hn
      have cw := hn'.of_add_mul_left_left.of_isCoprime_of_dvd_left
        (dvd_pow_self _ (by decide : 3≠0))
      obtain ⟨a,b,hab⟩ := hm.mul_left (cw.pow_left (m:=2))
      let t := a*d
      refine ⟨w+m^(j+1)*t,b*d-m^j*t^2*(3*w+m^(j+1)*t),?_⟩
      dsimp [t]
      simp only [pow_succ] at hd ⊢
      linear_combination hd-m^j*m*d*hab
  cases i with
  | zero => exact ⟨0,by simp⟩
  | succ j => exact lift j

theorem Factor.power {n : ℤ} {C : Eis} (hf : Factor n C) (j : ℕ) :
    Factor n (C^j) := by
  constructor
  · rw [star_pow]
    exact hf.prim.pow_left.pow_right
  · rw [map_pow]; exact hf.cop.pow_right
  · rw [map_pow]; exact hf.unit.pow_right
  · rw [map_pow]; exact roots hf.unit hf.cop.of_mul_left_right hf.root j

theorem generator {n : ℤ} (hn : n≠0) (ha : Allowed n) :
    ∃ C : Eis, Factor n C ∧ 1 < C.norm := by
  rcases ha with h|h
  · obtain ⟨a,b,hf,_,hg⟩ := plain hn (by omega)
    exact ⟨_,hf,hg⟩
  obtain ⟨a,b,hf,hd,hb⟩ := source h (show IsCoprime (3:ℤ) 2 from ⟨1,-1,by decide⟩)
  have nz : b≠0 := by
    rintro rfl
    have ha : 3∣a := by simpa using hd
    apply Int.prime_three.not_isUnit
    apply hf.unit.isUnit_of_dvd
    rw [norm_formula]
    simpa [pair] using dvd_pow ha (by decide : 2 ≠ 0)
  exact ⟨_,hf,large (Int.le_of_dvd (abs_pos.mpr nz) (by simpa using hb))⟩

theorem progression {n : ℤ} (hn : n≠0) (ha : Allowed n) :
    ∃ p : ℤ, 1 < p ∧ IsCoprime (24*n) p ∧
      ∀ j k : ℕ, Output n (p^j) (3^k) := by
  obtain ⟨C,hf,hg⟩ := generator hn ha
  refine ⟨C.norm,hg,hf.cop,fun j k => ?_⟩
  rw [←map_pow]
  exact at_factor hn ha (hf.power j) k

#print axioms progression
end ThreeCubesResearch.TriLift
