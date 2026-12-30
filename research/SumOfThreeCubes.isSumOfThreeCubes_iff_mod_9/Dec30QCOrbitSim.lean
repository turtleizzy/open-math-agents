import Dec30QCOrbitIntegral

/-! A conjugating similitude of controlled norm in the full unitary orbit. -/
namespace ThreeCubesResearch.QC

namespace Sim
open NormGrid FX.Unitary Matrix

variable {R : Type*} [CommRing R]

variable {w z x b B q Q n : R} {h d : Vec R}

theorem gram (s : w+z+1=0) (p : w*z=1)
    (l : N n d=q*b) (r : N n h=Q*B) :
    (P z w x B b*C n (block n 1 d h))ᵀ * J *
      (P w z x b B*C n (block n 1 h d)) = ((b*B)^2*(q*Q)) • J := by
  have u := pair_block (n:=n) (ε:=(1:R)) (δ:=1)
    (by rw [one_mul,l] : 1*N n d=q*b) (by rw [one_mul,r] : 1*N n h=Q*B)
  rw [transpose_mul,Matrix.mul_assoc,Matrix.mul_assoc,
    ←Matrix.mul_assoc (P z w x B b)ᵀ,←Matrix.mul_assoc ((P z w x B b)ᵀ*J),
    pair_P s p,Matrix.smul_mul,Matrix.mul_smul,
    ←Matrix.mul_assoc,pair_C,Matrix.mul_assoc,comp_C,u]
  have c : C n ⟨q*b*(Q*B),0,0⟩ = (q*b*(Q*B)) • (1 : Mat R) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [C]
  rw [c,Matrix.mul_smul,Matrix.mul_one,smul_smul]
  congr 1
  ring

theorem determinant (w z x : R) (l : N n d=q*b) (r : N n h=Q*B) :
    (P w z x b B*C n (block n 1 h d)).det=(b*B)^3*(q*Q*q) := by
  rw [det_mul,det_P,det_C,block,norm_sc,NormGrid.norm_mul,norm_adj,l,r]
  ring

theorem similitude [StarRing R] [IsDomain R] {e : R}
    (s : w+star w+1=0) (p : w*star w=1) (sn : star n=n) (sx : star x=x)
    (eq : x^3+e*b*star b=n)
    (l : N n d=q*b) (nb : b≠0) (hd : b ∣ ev (w*x) d) :
    ∃ T : Mat R, T*X n=M w (star w) x b (star b) e*T ∧
      Tᴴ*J*T=(q*star q) • J ∧ T.det=q*star q*q := by
  have hh : star b ∣ ev (star w*x) (bar d) := by
    obtain ⟨a,r⟩ := hd
    refine ⟨star a,?_⟩
    have t := congrArg star r
    rw [←bar_eval,star_mul,sx,star_mul] at t
    rw [_root_.mul_comm (star w) x,t,_root_.mul_comm]
  let h := bar d
  have u : bar h=d := bar_bar d
  have r : N n h=star q*star b := by
    rw [show h = bar d from rfl,bar_norm sn,l,star_mul,_root_.mul_comm]
  let Y := P w (star w) x b (star b)*C n (block n 1 h (bar h))
  let m := b*star b
  have hY (i j : Fin 3) : m ∣ Y i j := by
    apply all_columns s p eq hh
    rw [u]
    exact hd
  choose f hf using hY
  let T : Mat R := Matrix.of f
  have eT : Y=m • T := by ext i j; exact hf i j
  have mn : m≠0 := mul_ne_zero nb (star_ne_zero.mpr nb)
  refine ⟨T,cancel mn ?_,cancel (pow_ne_zero 2 mn) ?_,
    mul_left_cancel₀ (pow_ne_zero 3 mn) ?_⟩
  · rw [←Matrix.smul_mul,←Matrix.mul_smul,←eT]
    exact clear_conj s p eq _
  · have g : Yᴴ*J*Y=(m^2*(q*star q)) • J := by
      unfold Y
      rw [conjTranspose_mul,star_C sn,bar_block sn,star_one,star_P sx,
        ←transpose_mul,u]
      exact gram s p l r
    have st : star m=m := by simp [m,_root_.mul_comm]
    rw [eT,conjTranspose_smul,st,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,←sq] at g
    rw [smul_smul]
    exact g
  · have g : Y.det=m^3*(q*star q*q) := by
      unfold Y
      rw [u]
      exact determinant _ _ _ l r
    rw [eT,det_smul,Fintype.card_fin] at g
    exact g

#print axioms gram
#print axioms determinant
#print axioms similitude

end Sim

end ThreeCubesResearch.QC
