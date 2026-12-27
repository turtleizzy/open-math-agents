import Dec27TransferCrossing

/-! The second differences of the sum under successive conjugations. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

def ell (C : Eis) := C.re+C.im

def turn (V A : Eis) (l j : ℕ) : Eis := V^(l-j)*star V^j*A

theorem turn_zero (V A : Eis) (l : ℕ) : turn V A l 0=V^l*A := by simp [turn]

theorem turn_norm (V A : Eis) {l j : ℕ} (h : j≤l) :
    (turn V A l j).norm=(V^l*A).norm := by
  simp only [turn,map_mul,map_pow,QuadraticAlgebra.norm_star,←pow_add,Nat.sub_add_cancel h]

theorem turn_rel {m : ℤ} {V : Eis} (hv : Rel m V 1) (A : Eis) (l j : ℕ) :
    Rel m (turn V A l j) (V^l*A) := by
  have hs : Rel m (star V) 1 := by
    have e : Rel m (star V) (star (1:Eis)) :=
      ⟨hv.1.add (hv.2.mul_left (-1)),hv.2.neg⟩
    simpa using e
  have U := (((hv.pow (l-j)).mul (hs.pow j)).mul (Rel.refl A))
  have W := (hv.pow l).mul (Rel.refl A)
  simp only [one_pow,one_mul] at U W
  exact U.trans W.symm

theorem diff_le (V A : Eis) :
    V.norm*(ell (star V*A)-ell (V*A))^2 ≤ 12*V.im^2*(V*A).norm := by
  have h : (ell (star V*A)-ell (V*A))^2≤4*((star V-V)*A).norm := by
    rw [sub_mul,norm_formula]
    unfold ell
    simp only [re_sub,im_sub]
    nlinarith [sq_nonneg (((star V*A).re-(V*A).re)-((star V*A).im-(V*A).im))]
  have e : (star V-V).norm=3*V.im^2 := by
    simp only [norm_formula,re_sub,im_sub,re_star,im_star]
    ring
  apply (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans
  rw [map_mul,e,map_mul]
  exact le_of_eq (by ring)

theorem turn_recurrence (V A : Eis) :
    V.norm*((ell (V*(star V*A))-ell (V*(V*A))) -
      (ell (star V*(star V*A))-ell (V*(star V*A)))) =
      3*V.im^2*ell (V*(star V*A)) := by
  simp only [norm_formula,ell,re_mul,im_mul,re_star,im_star]
  ring

theorem remove_one (V A : Eis) {l j : ℕ} (h : j<l) :
    turn V A l j=V*turn V A (l-1) j := by
  unfold turn
  rw [show l-j=l-1-j+1 by omega,pow_succ']
  ring

theorem remove_other (V A : Eis) (l j : ℕ) :
    turn V A l (j+1)=star V*turn V A (l-1) j := by
  unfold turn
  rw [show l-(j+1)=l-1-j by omega,pow_succ']
  ring

theorem steps (V A : Eis) {K j : ℕ} (h : j≤K) :
    V.norm*(step (fun i => ell (turn V A (K+1) i)) j)^2 ≤
      12*V.im^2*(V^(K+1)*A).norm := by
  rw [←turn_norm V A (show j≤K+1 by omega)]
  dsimp only [step]
  rw [remove_one V A (show j<K+1 by omega),remove_other]
  exact diff_le V _

theorem second_steps (V A : Eis) {K j : ℕ} (h : j<K) :
    V.norm*(step (fun i => ell (turn V A (K+1) i)) j-
             step (fun i => ell (turn V A (K+1) i)) (j+1)) =
      3*V.im^2 * ell (turn V A (K+1) (j+1)) := by
  dsimp only [step]
  rw [remove_one V A (show j+1<K+1 by omega),remove_one V A (show j<K+1 by omega),
    remove_other V A (K+1) (j+1),Nat.add_sub_cancel,
    remove_other V A K j,remove_one V A h]
  exact turn_recurrence V _

#print axioms turn_rel
#print axioms steps
#print axioms second_steps

end ThreeCubesResearch.ResidualTransfer
