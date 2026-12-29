import Dec29GridDetMatrix

/-! The normalized determinant is linear in the three cubic expressions. -/
namespace ThreeCubesResearch.GridDet

open NormGrid EisensteinResidual QuadraticAlgebra SumOfThreeCubes

variable {n a : ℤ} {q : Eis} {A : Vec ℤ} {B : Vec Eis}
open CubicBalance.CREstimate
noncomputable section
variable {z X Y : ℂ}

theorem step (hz : z^3=n) : (z*w)^3=n := by rw [mul_pow,hz,w_cube,mul_one]

theorem step' (hz : z^3=n) : (z*w^2)^3=n := by
  rw [mul_pow,hz,← pow_mul,show (2:ℕ)*3=3*2 by decide,pow_mul,w_cube,one_pow,mul_one]

theorem det_eq (hz : z^3=n) (hs : X+Y= -2) (hp : 2*X*Y=3)
    (q : Eis) (A : Vec ℤ) (B : Vec Eis) :
    (grid X Y z q A B).det = -(error n q A B:ℂ)
      -3*q.norm*(X*(mul n A (R n B)).s*z+Y*(mul n A (R n B)).t*z^2) := by
  have hpq : emb q*emb (star q)=(q.norm:ℂ) := by
    rw [← map_mul,← norm_eis,map_intCast]
  have hphase : w*emb (star q)*emb (N (n:Eis) B)+w^2*emb q*emb (star (N (n:Eis) B)) =
      -((out n q B).re:ℂ)-(out n q B).im := by
    simpa only [out,star_mul,star_star,map_mul,mul_assoc,_root_.mul_comm,_root_.mul_left_comm]
      using phase (out n q B)
  have hw := weighted X Y z (mul n A (R n B))
  rw [← images hz,← images (step hz),← images (step' hz)] at hw
  have hm : (X+Y)*I₀ z A*((X*w^2+Y*w)*I₀ (z*w) A)*
      ((X*w+Y*w^2)*I₀ (z*w^2) A)=((N n A:ℤ):ℂ) := by
    rw [← splitA hz]
    linear_combination I₀ z A * I₀ (z*w) A * I₀ (z*w^2) A * weights hs hp
  unfold grid
  rw [entries,hm,hpq,splitB hz,splitC hz]
  unfold error
  push_cast
  linear_combination (q.norm:ℂ)*hphase-(q.norm:ℂ)*hw

def normalized (X Y z : ℂ) (q : Eis) (A : Vec ℤ) (B : Vec Eis) :=
  -(grid X Y z q A B).det/(3*(q.norm:ℂ)^2)

def first (n : ℤ) (q : Eis) (A : Vec ℤ) (B : Vec Eis) : ℚ :=
  ((mul n A (R n B)).s:ℚ)/q.norm

theorem normalized_eq (hz : z^3=n) (hs : X+Y= -2) (hp : 2*X*Y=3)
    (hq : q≠0) (A : Vec ℤ) (B : Vec Eis) :
    normalized X Y z q A B = (balance n q A B:ℂ)+
      (first n q A B:ℂ)*X*z+(second n q A B:ℂ)*Y*z^2 := by
  have hd : (q.norm:ℂ)≠0 := by exact_mod_cast (EisensteinResidual.norm_pos hq).ne'
  unfold normalized balance first second
  rw [det_eq hz hs hp]
  push_cast
  field_simp
  ring

#print axioms det_eq
#print axioms normalized_eq
end

end ThreeCubesResearch.GridDet
