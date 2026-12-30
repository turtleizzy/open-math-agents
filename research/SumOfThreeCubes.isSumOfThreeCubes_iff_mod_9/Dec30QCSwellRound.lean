import Dec30QCSwellMiddle

/-! Rounding a last modulus into the quadratic schedule costs at most two neighboring height parameters. -/
namespace ThreeCubesResearch.QC

namespace Swell
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim Leap Surge
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem band (gp : 0 < G) (w : G*(j+100)^2 ≤ d) :
    ∃ k i, j ≤ k ∧ k ≤ i ∧ i ≤ k+2 ∧
      (i+100)*(G*(k+100)) ≤ d ∧ d < (i+101)*(G*(k+100)) := by
  let t := Nat.sqrt (d/G)
  have a : j+100 ≤ t := by
    apply Nat.le_sqrt.mpr
    apply (Nat.le_div_iff_mul_le gp).mpr
    rwa [← sq,mul_comm]
  have y : t*(G*t) ≤ d := by
    rw [← mul_assoc,mul_comm t,mul_assoc,mul_comm G]
    exact (Nat.le_div_iff_mul_le gp).mp (Nat.sqrt_le _)
  have z : d < (t+3)*(G*t) := by
    have u : d/G < (t+1)*(t+1) := Nat.sqrt_lt.mp (by change t<t+1;omega)
    have v := (Nat.div_lt_iff_lt_mul gp).mp u
    rw [show (t+3)*(G*t)=((t+3)*t)*G by ring]
    exact v.trans_le (Nat.mul_le_mul_right _ (by nlinarith only [a]))
  have p : 0 < G*t := Nat.mul_pos gp (by omega)
  let r := d/(G*t)
  have c : t ≤ r := (Nat.le_div_iff_mul_le p).mpr y
  have h : r < t+3 := (Nat.div_lt_iff_lt_mul p).mpr z
  have q : r*(G*t) ≤ d := Nat.div_mul_le_self _ _
  have e : d < (r+1)*(G*t) := (Nat.div_lt_iff_lt_mul p).mp (show r < r+1 by omega)
  refine ⟨t-100,r-100,by omega,by omega,by omega,?_⟩
  rw [show r-100+100=r by omega,show t-100+100=t by omega,show r-100+101=r+1 by omega]
  exact ⟨q,e⟩

theorem locate (gp : 0 < G) (lo : 2^(G*(j+100)^2) ≤ r) :
    ∃ k i, j ≤ k ∧ k ≤ i ∧ i ≤ k+2 ∧
      2^(i*(G*(k+100))+100*(G*(k+100))) ≤ r ∧
      r ≤ 2^(i*(G*(k+100))+101*(G*(k+100))) := by
  let d := Nat.log 2 r
  have p : 0 < r := (pow_pos (by decide) _).trans_le lo
  have y : 2^d ≤ r := Nat.pow_log_le_self _ p.ne'
  have z : r < 2^(d+1) := Nat.lt_pow_succ_log_self (by decide) _
  have a := (Nat.pow_lt_pow_iff_right (by decide : (1:ℕ) < 2)).mp (lo.trans_lt z)
  obtain ⟨k,i,t,w,b,u,v⟩ := band (j:=j) gp (by omega : G*(j+100)^2 ≤ d)
  rw [add_mul] at u v
  exact ⟨k,i,t,w,b,(Nat.pow_le_pow_right (by decide) u).trans y,
    z.le.trans (Nat.pow_le_pow_right (by decide) v)⟩

#print axioms band
#print axioms locate
end
end Swell

end ThreeCubesResearch.QC
