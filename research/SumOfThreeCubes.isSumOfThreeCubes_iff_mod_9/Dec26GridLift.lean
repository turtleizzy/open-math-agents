import Dec26GridQuadratic
import Dec26GridNonzero

/-! Exact integral lifting to a pair of norm equations. An arbitrary
nonzero lattice vector dividing on evaluation suffices, including at 3. -/

namespace ThreeCubesResearch.NormGrid
open EisensteinResidual QuadraticAlgebra

def pair (x y : ℤ) : Eis := ⟨x,y⟩

theorem pair_cube (C : Eis) : C.re^3 + C.im^3 = (C.re + C.im)*C.norm := by
  rw [norm_formula]
  ring

structure Lift (n : ℤ) (q : Eis) (A : Vec ℤ) (B : Vec Eis) (C : Eis) (z : ℤ) : Prop where
  nonzero : q ≠ 0
  col : N (n:Eis) B = q*C
  row : mul n A (R n B) = sc q.norm (thetaSub z)
  balance : N n A = q.norm^2*(C.re+C.im)

theorem Lift.sound {n z : ℤ} {C q : Eis} {A : Vec ℤ} {B : Vec Eis}
    (h : Lift n q A B C z) : C.re^3+C.im^3+z^3=n := by
  have h0 := (EisensteinResidual.norm_pos h.nonzero).ne'
  have eqn := congrArg (N n) h.row
  rw [norm_mul,norm_sc,norm_theta,h.balance,norm_R,h.col,map_mul] at eqn
  rw [pair_cube]
  apply mul_left_cancel₀ (pow_ne_zero 3 h0)
  linear_combination eqn

theorem lift_grid {n z : ℤ} {C : Eis} {B : Vec Eis}
    (hn : ¬∃ a : ℤ, a^3=n) (hc : C ≠ 0) (he : C.re^3+C.im^3+z^3=n)
    (hb : B.r ≠ 0 ∨ B.s ≠ 0 ∨ B.t ≠ 0) (hd : C ∣ ev (z:Eis) B) :
    ∃ (q : Eis) (A : Vec ℤ), Lift n q A B C z ∧
      mul n (thetaSub z) (adj n (R n B)) = sc C.norm A := by
  have heq : n-z^3=C.norm*(C.re+C.im) := by rw [← he,pair_cube]; ring
  have hdz : C.norm ∣ n-z^3 := ⟨_,heq⟩
  obtain ⟨q,hq⟩ := N_dvd hdz hd
  rw [_root_.mul_comm] at hq
  have hq0 : q ≠ 0 := by
    intro hz
    exact nonvanishing hn hb (by rw [hq,hz,zero_mul])
  obtain ⟨A,ha⟩ := divides_adjoint hdz (R_dvd hdz hd)
  have hr : N n (R n B) = q.norm*C.norm := by rw [norm_R,hq,map_mul]
  have hm := (EisensteinResidual.norm_pos hc).ne'
  have row : mul n A (R n B) = sc q.norm (thetaSub z) := by
    apply sc_inj hm
    rw [← mul_sc,← ha,adj_cancel,hr]
    apply Vec.ext <;> simp only [sc] <;> ring
  refine ⟨q,A,⟨hq0,hq,row,?_⟩,ha⟩
  have eqn := congrArg (N n) row
  rw [norm_mul,norm_sc,norm_theta,hr,heq] at eqn
  apply mul_right_cancel₀ (mul_ne_zero (EisensteinResidual.norm_pos hq0).ne' hm)
  linear_combination eqn

def out (n : ℤ) (q : Eis) (B : Vec Eis) : Eis := star q * N (n:Eis) B

/-- The three cubic equations in nine scalar variables and two fixed
divisibility tests. The first test is over the Eisenstein integers. -/
structure Grid (n : ℤ) (q : Eis) (A : Vec ℤ) (B : Vec Eis) : Prop where
  nonzero : q ≠ 0
  div_col : q ∣ N (n:Eis) B
  div_row : q.norm ∣ (mul n A (R n B)).r
  linear_coeff : (mul n A (R n B)).s = q.norm
  quadratic_coeff : (mul n A (R n B)).t = 0
  norm_eq : N n A = q.norm*((out n q B).re+(out n q B).im)

theorem out_eq {n : ℤ} {q C : Eis} {B : Vec Eis} (h : N (n:Eis) B = q*C) :
    out n q B = (q.norm:Eis)*C := by
  rw [out,h,norm_eis]
  ring

theorem grid_iff (n : ℤ) (q : Eis) (A : Vec ℤ) (B : Vec Eis) :
    Grid n q A B ↔ ∃ C z, Lift n q A B C z := by
  constructor
  · intro h
    obtain ⟨C,hc⟩ := h.div_col
    obtain ⟨z,hz⟩ := h.div_row
    refine ⟨C,-z,⟨h.nonzero,hc,?_,?_⟩⟩
    · apply Vec.ext <;> simp only [sc,thetaSub,neg_neg,mul_one,mul_zero]
      · exact hz
      · exact h.linear_coeff
      · exact h.quadratic_coeff
    · rw [h.norm_eq,out_eq hc]
      simp only [re_mul,im_mul,re_intCast,im_intCast,Int.cast_id]
      ring
  · rintro ⟨C,z,h⟩
    refine ⟨h.nonzero,⟨C,h.col⟩,⟨-z,?_⟩,?_,?_,?_⟩
    · rw [h.row]; rfl
    · simp [h.row,sc,thetaSub]
    · simp [h.row,sc,thetaSub]
    · rw [h.balance,out_eq h.col]
      simp only [re_mul,im_mul,re_intCast,im_intCast,Int.cast_id]
      ring

#print axioms Lift.sound
#print axioms lift_grid
#print axioms grid_iff
end ThreeCubesResearch.NormGrid
