import Dec26LiftProject

/-! Passing from finite tests to one exact norm equation with a chosen
integral multiplier. The final sum constraint is preserved modulo m. -/
namespace ThreeCubesResearch.NormLift
open EisensteinResidual QuadraticAlgebra NormGrid

theorem prescribed {n m P : ℤ} {r t : Eis} (hn : n≠0) (hm : m≠0)
    (hr : r≠0) (ht : t≠0) (hp : t.norm=r.norm*P)
    (B : Vec Eis) (C : Eis)
    (h : (R n B).s ≡ 1 [ZMOD (24*n*(m*t.norm))^2])
    (h' : (R n B).t ≡ 0 [ZMOD (24*n*(m*t.norm))^2])
    (hC : t*(m:Eis) ∣ r*N (n:Eis) B-t*C) :
    ∃ (X Y z : ℤ), z^3+P*form X Y=n ∧ C.re ≡ X [ZMOD m] ∧ C.im ≡ Y [ZMOD m] := by
  obtain ⟨B',z,he,_,_,_,k,hk⟩ := lift_norm hn (mul_ne_zero hm
    (EisensteinResidual.norm_pos ht).ne') B h h'
  obtain ⟨s,hs⟩ := hC
  let w := s+r*star t*k
  let C' := C+(m:Eis)*w
  have hw : r*N (n:Eis) B'=t*C' := by
    rw [Int.cast_mul,norm_eis] at hk
    dsimp [C',w]
    linear_combination r*hk+hs
  have hN := congrArg (N n) he
  rw [norm_R,norm_theta] at hN
  have hW := congrArg QuadraticAlgebra.norm hw
  rw [map_mul,map_mul,hp,hN,norm_formula C'] at hW
  refine ⟨C'.re,C'.im,z,?_,Int.modEq_iff_dvd.mpr ⟨w.re,?_⟩,
    Int.modEq_iff_dvd.mpr ⟨w.im,?_⟩⟩
  · apply mul_left_cancel₀ (EisensteinResidual.norm_pos hr).ne'
    unfold form
    linear_combination -hW
  · simp [C']
  · simp [C']

theorem prescribed_trace {n m P : ℤ} {r t : Eis} (hn : n≠0) (hm : m≠0)
    (hr : r≠0) (ht : t≠0) (hp : t.norm=r.norm*P)
    (B : Vec Eis) (C : Eis)
    (h : (R n B).s ≡ 1 [ZMOD (24*n*(m*t.norm))^2])
    (h' : (R n B).t ≡ 0 [ZMOD (24*n*(m*t.norm))^2])
    (hC : t*(m:Eis) ∣ r*N (n:Eis) B-t*C) (hs : C.re+C.im ≡ P [ZMOD m]) :
    ∃ (x y z : ℤ), z^3+P*form x y=n ∧ x+y ≡ P [ZMOD m] ∧
      x^3+y^3+z^3 ≡ n [ZMOD m] := by
  obtain ⟨x,y,z,he,hx,hy⟩ := prescribed hn hm hr ht hp B C h h' hC
  have hh := (hx.add hy).symm.trans hs
  refine ⟨x,y,z,he,hh,?_⟩
  rw [show x^3+y^3+z^3=z^3+(x+y)*form x y by unfold form;ring,←he]
  exact (Int.ModEq.refl _).add (hh.mul_right _)

#print axioms prescribed_trace

end ThreeCubesResearch.NormLift
