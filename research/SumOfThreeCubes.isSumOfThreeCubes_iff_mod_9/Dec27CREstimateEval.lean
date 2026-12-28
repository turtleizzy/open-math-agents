import Dec27CREstimateEmbed

/-! Pointwise coarse bounds for all three embeddings of the cubic order. -/
namespace ThreeCubesResearch.CubicBalance.CREstimate
open NormGrid EisensteinResidual QuadraticAlgebra

noncomputable section
variable {n C D r : ℤ} {U : Vec ℤ}

def eva (z : ℂ) (P : Vec ℤ) := ev z (lifted (liftE P))

theorem eva_mul {z : ℂ} (hz : z^3=(n:ℂ)) (P Q : Vec ℤ) :
    eva z (mul n P Q) = eva z P * eva z Q := by
  have e := eval_mul (n:ℂ) z (lifted (liftE P)) (lifted (liftE Q))
  rw [hz,sub_self,zero_mul,add_zero] at e
  unfold eva
  rw [←e]
  simp [lifted,liftE,mul]

theorem eva_sq {z : ℂ} (hz : z^3=(n:ℂ)) (h : mul n U U=⟨C,-D,0⟩) :
    (eva z U)^2=(C:ℂ)-D*z := by
  rw [sq,←eva_mul hz,h]
  simp [eva,lifted,liftE,ev,sub_eq_add_neg]

theorem evG {z : ℂ} (hz : z^3=(n:ℂ)) (C D r : ℤ) :
    eva z (G n C D r)=3*(C:ℂ)^2*r^2+(C+D*z)^2*(C-D*z) := by
  simp [eva,lifted,liftE,ev,G,W,map_ofNat]
  linear_combination (D:ℂ)^3*hz

theorem embJ (x y : ℤ) : emb (J x y)=(x:ℂ)+emb (J 0 1)*y := by
  simp [emb,J]
  ring

theorem evP {z : ℂ} (hz : z^3=(n:ℂ)) (C D r : ℤ) (U : Vec ℤ) :
    ev z (lifted (block n C D r U)) =
      3*(C:ℂ)*r^2+((C:ℂ)^2-C*(D*z)+(D*z)^2)+emb (J 0 1)*r*((C:ℂ)+D*z)*eva z U := by
  have h : eva z ⟨C,D,0⟩=(C:ℂ)+D*z := by simp [eva,lifted,liftE,ev]
  rw [←h, mul_assoc (_*_) _ (eva z U), ← eva_mul hz]
  rw [NormGrid.mul_comm _ _ U]
  unfold block
  generalize mul n U ⟨C,D,0⟩=V
  simp [eva,lifted,liftE,ev,join,L,sc,emb,J]
  ring

theorem root_small {z : ℂ} (hz : z^3=(n:ℂ)) (h : Data n C D U)
    (q : (|n|+2)*D<C) : ‖(D:ℂ)*z‖≤(C:ℝ) := by
  have hz3 : ‖z‖^3=|(n:ℝ)| := by rw [←norm_pow,hz,Complex.norm_intCast]
  have hz1 : ‖z‖≤|(n:ℝ)|+2 := by
    have nz := _root_.norm_nonneg z
    nlinarith [mul_nonneg nz (sq_nonneg (‖z‖-1)),abs_nonneg (n:ℝ)]
  rw [_root_.norm_mul,Complex.norm_intCast,abs_of_pos (by exact_mod_cast h.dpos : 0<(D:ℝ))]
  calc
    _ ≤ D*(|(n:ℝ)|+2) := by have := h.dpos;gcongr
    _ ≤ _ := by rw [_root_.mul_comm];exact_mod_cast q.le

theorem U_small {z : ℂ} (hz : z^3=(n:ℂ)) (h : Data n C D U)
    (hD : ‖(D:ℂ)*z‖≤(C:ℝ)) : ‖eva z U‖≤2*(C:ℝ) := by
  have pc : (1:ℝ)≤C := by exact_mod_cast (show (1:ℤ)≤C by have := h.cpos;omega)
  have h2 : ‖eva z U‖^2≤2*(C:ℝ) := by
    rw [←norm_pow,eva_sq hz h.square]
    apply (norm_sub_le ..).trans
    rw [Complex.norm_intCast,abs_of_nonneg (by linarith : (0:ℝ)≤C)]
    linarith
  nlinarith

#print axioms evP
#print axioms U_small
end
end ThreeCubesResearch.CubicBalance.CREstimate
