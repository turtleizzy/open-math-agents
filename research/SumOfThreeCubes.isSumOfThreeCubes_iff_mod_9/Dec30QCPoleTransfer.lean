import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-! From finite-field count differences on three cyclic quotients to a common torsion exponent. -/
namespace ThreeCubesResearch.QC

namespace Pole.Transfer

def orderTwo (p c₂ : ℤ) : ℤ := p^2+1+c₂/2

def orderThree (p c₂ : ℤ) : ℤ := p^3+1+(p+1)*c₂/2

def orderFour (p c₂ c₄ : ℤ) : ℤ := p^4+1+(p^2+1)*c₂/2+(2*c₄+c₂^2)/8

theorem orders :
    orderTwo 11 (-28)=108 ∧ orderTwo 23 74=567 ∧
    orderThree 11 12=1404 ∧ orderThree 41 84=70686 ∧
    orderFour 11 (-8) 376=14256 ∧ orderFour 23 64 580=297459 := by
  norm_num [orderTwo,orderThree,orderFour]

variable {A : Type*} [AddCommGroup A]

private theorem combine {x : A} {a b u v : ℤ} (ha : a • x=0) (hb : b • x=0)
    (he : u*a+v*b=54) : (54:ℤ) • x=0 := by
  rw [← he,add_zsmul,mul_zsmul,mul_zsmul,ha,hb,zsmul_zero,zsmul_zero,add_zero]

theorem kill {x y z : A} (ha : orderTwo 11 (-28) • x=0) (hb : orderTwo 23 74 • x=0)
    (hc : orderThree 11 12 • y=0) (hd : orderThree 41 84 • y=0)
    (he : orderFour 11 (-8) 376 • z=0) (hf : orderFour 23 64 580 • z=0) :
    (54:ℤ) • (x+y+z)=0 := by
  obtain ⟨e₁,e₂,e₃,e₄,e₅,e₆⟩ := orders
  have hx := combine (u:= -10) (v:=2) ha hb (by rw [e₁,e₂];norm_num)
  have hy := combine (u:= -151) (v:=3) hc hd (by rw [e₃,e₄];norm_num)
  have hz := combine (u:=4966) (v:= -238) he hf (by rw [e₅,e₆];norm_num)
  rw [zsmul_add,zsmul_add,hx,hy,hz,add_zero,add_zero]

theorem lift {u a b c d e f : A} (h₁ : a+d+f=0) (h₂ : b+c+e=0)
    (hk : (54:ℤ) • ((u+a+b)+(u+c+d)+(u+e+f))=0) : (162:ℤ) • u=0 := by
  have hv : (u+a+b)+(u+c+d)+(u+e+f)=(3:ℤ) • u + (a+d+f)+(b+c+e) := by abel
  rw [hv,h₁,h₂,add_zero,add_zero,← mul_zsmul] at hk
  exact hk

#print axioms orders
#print axioms kill
#print axioms lift

end Pole.Transfer

end ThreeCubesResearch.QC
