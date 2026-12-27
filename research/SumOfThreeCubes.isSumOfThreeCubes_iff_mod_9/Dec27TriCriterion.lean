import Dec27TriLift
import Dec26GUProduct
import FormalConjectures.Wikipedia.SumOfThreeCubes

/-! Three cubic equations in nine coefficients with two bounded integer parameters.
No divisibility assumption is necessary on the constant term of the product. -/
namespace ThreeCubesResearch.ThreeFactors
open NormGrid SumOfThreeCubes

variable {n a b s d x y z : ℤ} {A B C : Vec ℤ}

def defect (n a b : ℤ) (A B C : Vec ℤ) :=
  N n C+3*(a*b)*(b*N n A+a*N n B)-6*(a*b)*(triple n A B C).r

structure System (n a b d : ℤ) (A B C : Vec ℤ) : Prop where
  left : Allowed n a
  right : Allowed n b
  divA : a ∣ N n A
  divB : b ∣ N n B
  lin : (triple n A B C).s = -(a*b)*d
  quad : (triple n A B C).t = 0
  balance : defect n a b A B C = 0

theorem Lift.gap (h : Lift n a b s d x y z A B C) :
    defect n a b A B C = 3*(a*b)^2*(x+y+z-2*s) := by
  unfold defect
  rw [h.nC,h.nA,h.nB,h.product]
  simp only [sc,base]
  ring

theorem Lift.exact (h : Lift n a b s d x y z A B C) (e : x+y+z=2*s) :
    System n a b d A B C := by
  refine ⟨h.left,h.right,⟨x,h.nA⟩,⟨y,h.nB⟩,?_,?_,?_⟩
  · rw [h.product]
    simp only [sc,base]
    ring
  · rw [h.product]
    simp [sc,base]
  · rw [h.gap,e,sub_self,mul_zero]

private theorem root {u v H g : ℤ} (hg : g≠0)
    (eq : H^3-n*d^3*g^3 = 3*g^2*u*v*(2*H-g*(u+v))) :
    ∃ s : ℤ, H=g*s ∧ n*d^3=(s-u)^3+(s-v)^3+(u+v-s)^3 := by
  have hq : (g:ℚ)≠0 := by exact_mod_cast hg
  have e : (H:ℚ)^3-n*d^3*g^3 = 3*g^2*u*v*(2*H-g*(u+v)) := by exact_mod_cast eq
  obtain ⟨s,hs⟩ := Dec26GU.rat_root (x:=(H:ℚ)/g) (s:=6*u*v) (b:=n*d^3-3*u*v*(u+v))
    (by push_cast; field_simp; linear_combination e)
  have h : H=g*s := by
    have eq' := (eq_div_iff hq).mp hs
    rw [_root_.mul_comm]
    exact_mod_cast eq'.symm
  refine ⟨s,h,?_⟩
  rw [h] at eq
  apply mul_left_cancel₀ (pow_ne_zero 3 hg)
  linear_combination -eq

theorem System.decode (h : System n a b d A B C) :
    a*b ∣ (triple n A B C).r ∧ IsSumOfThreeCubes (n*d^3) := by
  obtain ⟨u,hu⟩ := h.divA
  obtain ⟨v,hv⟩ := h.divB
  have hc : N n C=3*(a*b)*(2*(triple n A B C).r-a*b*(u+v)) := by
    have e := h.balance
    unfold defect at e
    rw [hu,hv] at e
    linear_combination e
  have eq := prod_norm n A B C
  rw [hu,hv,hc,show N n (triple n A B C) =
      (triple n A B C).r^3-n*d^3*(a*b)^3 by
    unfold N
    rw [h.lin,h.quad]
    ring] at eq
  have ha := h.left.1
  have hb := h.right.1
  obtain ⟨s,hs,e⟩ := root (u:=u) (v:=v) (H:=(triple n A B C).r) (n:=n) (d:=d)
    (mul_ne_zero (by omega : a≠0) (by omega : b≠0)) (by linear_combination eq)
  exact ⟨⟨s,hs⟩,_,_,_,e⟩

theorem criterion (hn : ReciprocalPlane.Noncube n) :
    IsSumOfThreeCubes n ↔ ∃ a b A B C, System n a b 1 A B C := by
  constructor
  · rintro ⟨i,j,k,h⟩
    let s := i+j+k
    have he : 3*(s-i)*(s-j)*(s-k)=s^3-n := by
      unfold s
      linear_combination h
    obtain ⟨a,b,A,B,C,hh⟩ := lift hn he
    exact ⟨a,b,A,B,C,hh.exact (by unfold s; ring)⟩
  · rintro ⟨a,b,A,B,C,h⟩
    simpa using h.decode.2

#print axioms System.decode
#print axioms criterion
end ThreeCubesResearch.ThreeFactors
