import Dec26TriGlue

/-! Handle all primes of a primitive Eisenstein denominator at once by
splitting its conjugate factors. A root modulo the first power suffices. -/
namespace ThreeCubesResearch.TriLift
open NormGrid EisensteinResidual QuadraticAlgebra NormLift

theorem split_input {C : Eis} {n w : ℤ} (hc : IsCoprime C (star C))
    (hw : C.norm ∣ n-w^3) : ∃ B, Test n (C.norm^2) B ∧ C ∣ N (n:Eis) B := by
  obtain ⟨x,y,hxy⟩ := (hc.pow_left (m:=2)).pow_right (n:=2)
  let e := y*(star C)^2
  have hf : 1-e=x*C^2 := by dsimp [e]; linear_combination -hxy
  have h1 : C.norm^2 ∣ e.norm := by
    refine ⟨y.norm,?_⟩
    simp [e,_root_.mul_comm]
  have h2 : C.norm^2 ∣ (1-e).norm := by
    rw [hf,map_mul,map_pow]
    exact dvd_mul_left _ _
  let B : Vec Eis := ⟨1-(((w+1:ℤ):Eis))*e,e,0⟩
  refine ⟨B,⟨?_,?_⟩,N_dvd hw ?_⟩
  · have eq : (R n B).s-1= -(2*w+1)*e.norm-(1-e).norm := by
      simp [R,B,polar,norm_formula]
      ring
    apply Int.ModEq.symm
    apply Int.modEq_iff_dvd.mpr
    rw [eq]
    exact dvd_sub (dvd_mul_of_dvd_right h1 _) h2
  · apply Int.modEq_zero_iff_dvd.mpr
    simpa [B,R,polar] using h1
  · rw [show ev (w:Eis) B=1-e by simp [ev,B];ring,hf]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) _

theorem exact_norm {n m : ℤ} {C : Eis} (hn : n ≠ 0) (hm : m ≠ 0)
    (hc : IsCoprime C (star C)) (he : IsCoprime (24*n*m) C.norm)
    (h : ∃ w : ℤ, C.norm ∣ n-w^3) (cn : C ≠ 0)
    (A : Vec Eis) (hA : Test n ((24*n*m)^2) A) :
    ∃ (z : ℤ) (b : Eis), z^3+C.norm*b.norm=n ∧
      (m:Eis) ∣ C*b-N (n:Eis) A := by
  obtain ⟨w,hw⟩ := h
  obtain ⟨B,hB,hcB⟩ := split_input hc hw
  obtain ⟨X,hX,ha,hb⟩ := glue (he.pow_left.pow_right) hA hB
  have eq : (24*n*m)^2*C.norm^2 = (24*n*(m*C.norm))^2 := by ring
  rw [eq] at hX
  obtain ⟨U,z,hu,_,_,_,hd⟩ := lift_norm hn (mul_ne_zero hm
    (EisensteinResidual.norm_pos cn).ne') X hX.1 hX.2
  have ct : C ∣ (C.norm:Eis) := by rw [norm_eis]; exact dvd_mul_right _ _
  have d₁ := (show C ∣ ((m*C.norm:ℤ):Eis) by rw [Int.cast_mul]; exact dvd_mul_of_dvd_right ct _).trans hd
  have d₂ := (show C ∣ ((C.norm^2:ℤ):Eis) by
    rw [Int.cast_pow]
    exact dvd_pow ct (by decide : 2 ≠ 0)).trans hb
  obtain ⟨b,eb⟩ := (dvd_sub_left ((dvd_sub_left hcB).mp d₂)).mp d₁
  refine ⟨z,b,?_,?_⟩
  · have hh := congrArg (N n) hu
    rw [norm_R,norm_theta,eb,map_mul] at hh
    linear_combination hh
  · rw [←eb]
    have hl : m ∣ (24*n*m)^2 := dvd_pow (dvd_mul_left _ _) (by decide : 2 ≠ 0)
    have hm' := (map_dvd (Int.castRingHom Eis) (dvd_mul_right m C.norm)).trans hd
    have ha' := (map_dvd (Int.castRingHom Eis) hl).trans ha
    simpa only [sub_add_sub_cancel,Int.coe_castRingHom] using dvd_add hm' ha'

#print axioms split_input
#print axioms exact_norm
end ThreeCubesResearch.TriLift
