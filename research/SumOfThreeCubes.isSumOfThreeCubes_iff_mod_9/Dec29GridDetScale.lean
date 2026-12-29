import Dec29GridDetRigid
import Dec26GridFixed

/-! The constant coefficient is automatically divisible when the two errors vanish. -/
namespace ThreeCubesResearch.GridDet

open NormGrid EisensteinResidual QuadraticAlgebra SumOfThreeCubes

variable {n a : ℤ} {q : Eis} {A : Vec ℤ} {B : Vec Eis}

open Polynomial

theorem root {x : ℚ} (h : x^3=n) : ∃ k : ℤ, (k:ℚ)=x := by
  apply IsIntegrallyClosed.isIntegral_iff.mp
  refine ⟨X^3-C n,monic_X_pow_sub_C _ (by decide),?_⟩
  simp only [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,algebraMap_int_eq,Int.coe_castRingHom,h,sub_self]

theorem rat_non (hn : ¬ ∃ z : ℤ, z^3=n) (t : ℚ) : t^3≠n := by
  intro h
  obtain ⟨x,hx⟩ := root h
  subst t
  exact hn ⟨x,by exact_mod_cast h⟩

def error (n : ℤ) (q : Eis) (A : Vec ℤ) (B : Vec Eis) :=
  q.norm*((out n q B).re+(out n q B).im)-N n A

theorem restore (hq : q≠0) (hd : q ∣ N (n:Eis) B)
    (hl : (mul n A (R n B)).s=q.norm*a)
    (hb : (mul n A (R n B)).t=0)
    (hf : error n q A B=0) : GridAt n q A B a := by
  unfold error at hf
  have hz : N n A=q.norm*((out n q B).re+(out n q B).im) :=
    (sub_eq_zero.mp hf).symm
  refine ⟨hq,hd,?_,hl,hb,hz⟩
  obtain ⟨D,hD⟩ := hd
  let P := mul n A (R n B)
  have e : P.r^3 = q.norm^3*((D.re+D.im)*D.norm-n*a^3) := by
    have ee : P.r^3+n*(q.norm*a)^3=N n P := by
      change P.s=q.norm*a at hl
      change P.t=0 at hb
      rw [show N n P=P.r^3+n*P.s^3+n^2*P.t^3-3*n*P.r*P.s*P.t from rfl,hl,hb]
      ring
    dsimp [P] at ee ⊢
    rw [NormGrid.norm_mul,hz,norm_R,hD,map_mul,out_eq hD] at ee
    simp only [re_mul,im_mul,re_intCast,im_intCast,Int.cast_id] at ee
    linear_combination ee
  have hq' := (EisensteinResidual.norm_pos hq).ne'
  obtain ⟨k,hk⟩ := root (n:=(D.re+D.im)*D.norm-n*a^3) (x:=(P.r:ℚ)/q.norm) (by
    rw [div_pow,div_eq_iff (pow_ne_zero 3 (by exact_mod_cast hq')),_root_.mul_comm]
    exact_mod_cast e)
  refine ⟨k,?_⟩
  have hh := (div_eq_iff (show (q.norm:ℚ)≠0 by exact_mod_cast hq')).mp hk.symm
  rw [_root_.mul_comm] at hh
  exact_mod_cast hh

#print axioms root
#print axioms rat_non
#print axioms restore

end ThreeCubesResearch.GridDet
