import Dec30QCFlagMatrix
import Dec30QCOrbitSim

/-! Keeping the third column while clearing the denominator of the similitude. -/
namespace ThreeCubesResearch.QC

namespace Flag
open EisensteinResidual QuadraticAlgebra

open NormGrid Matrix FX.Unitary

private theorem descent {Y U V : Mat Eis} {m δ d : Eis}
    (hm : m ≠ 0) (hs : star m=m) (hd : ∀ i j, m ∣ Y i j)
    (hy : Y*U=V*Y) (hg : Yᴴ*FX.Unitary.J*Y=(m^2*δ) • FX.Unitary.J)
    (he : Y.det=m^3*d) :
    ∃ T : Mat Eis, Y=m • T ∧ T*U=V*T ∧
      Tᴴ*FX.Unitary.J*T=δ • FX.Unitary.J ∧ T.det=d := by
  choose f hf using hd
  let T : Mat Eis := Matrix.of f
  have eT : Y=m • T := by apply Matrix.ext; intro i j; exact hf i j
  refine ⟨T,eT,cancel hm ?_,cancel (pow_ne_zero 2 hm) ?_,
    mul_left_cancel₀ (pow_ne_zero 3 hm) ?_⟩
  · rw [←Matrix.smul_mul,←Matrix.mul_smul,←eT,hy]
  · rw [eT,conjTranspose_smul,hs,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,←sq] at hg
    rw [smul_smul]
    exact hg
  · rw [eT,det_smul,Fintype.card_fin] at he
    exact he

def packet (n : ℤ) (g : Vec Eis) := block (n:Eis) 1 (bar g) g

theorem frame {n x y z : ℤ} {g : Vec Eis} {q : Eis}
    (hq : q ≠ 0)
    (he : x^3+y^3+z^3=n)
    (hn : N (n:Eis) g=q*beta y z)
    (hb : beta y z≠0) (hd : beta y z ∣ ev (W*x) g) :
    let L := packet n g
    let m := ((beta y z).norm:Eis)
    ∃ a b c : Eis, Column q a b c x y z ∧
      m*a=star (beta y z)*(L.s-W*x*L.t) ∧
      m*b=m*L.t ∧
      m*c=star W*x*L.s+W*(x:Eis)^2*L.t+L.r := by
  let B := beta y z
  let m := B*star B
  have mn : m≠0 := mul_ne_zero hb (star_ne_zero.mpr hb)
  have eq : (x:Eis)^3+(y+z:Eis)*B*star B=n := by
    unfold B
    rw [_root_.mul_assoc,beta_norm,←Int.cast_pow,←Int.cast_add,←Int.cast_mul,
      ←Int.cast_add,marked]
    congr 1
    linear_combination he
  have hh : star B ∣ ev (star W*x) (bar g) := by
    obtain ⟨a,r⟩ := hd
    refine ⟨star a,?_⟩
    have t := congrArg star r
    rw [←bar_eval,star_mul,star_intCast,star_mul] at t
    rw [_root_.mul_comm (star W) x,t,_root_.mul_comm]
  let Y := P W (star W) x B (star B)*C (n:Eis) (packet n g)
  have dv : ∀ i j, m ∣ Y i j := Sim.all_columns Wtrace Wnorm eq hh hd
  have u : N (n:Eis) (bar g) = star q*star B := by
    rw [bar_norm (star_intCast n),hn,star_mul,_root_.mul_comm]
  have hy : Y*X (n:Eis)=target x y z*Y := clear_conj Wtrace Wnorm eq _
  have hg : Yᴴ*FX.Unitary.J*Y=(m^2*(q*star q)) • FX.Unitary.J := by
    unfold Y packet
    rw [conjTranspose_mul,star_C (star_intCast n),star_P (star_intCast x),←transpose_mul]
    have p : star (1:Eis)=1 := star_one _
    rw [show block (n:Eis) 1 (bar g) g=block (n:Eis) 1 (bar g) (bar (bar g))
      by rw [bar_bar],bar_block (star_intCast n),p,bar_bar]
    exact Sim.gram Wtrace Wnorm hn u
  have hdet : Y.det=m^3*(q*star q*q) := Sim.determinant _ _ _ hn u
  have sm : star m=m := by simp [m,_root_.mul_comm]
  obtain ⟨T,t,hs,h₁,h₂⟩ := descent mn sm dv hy hg hdet
  dsimp only
  rw [NormGrid.norm_eis]
  refine ⟨_,_,_,column hq hs h₁ h₂,?_,?_,?_⟩
  all_goals
    change m*T _ 2=_
    rw [show m*T _ 2=(Y _ 2) by rw [t];rfl]
    simp [Y,P,C,B]
    <;> ring

#print axioms frame

end Flag

end ThreeCubesResearch.QC
