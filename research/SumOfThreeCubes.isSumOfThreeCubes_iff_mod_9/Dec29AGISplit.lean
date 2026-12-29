import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Identities for the degree twelve change of parameter on a tangent pencil.
The theorem split gives, in the residue field itself, a cube root of n and
a square root of −w. The last two identities are in the ring modulo π³.
-/
namespace ThreeCubesResearch.AGI.Split

section Algebra
variable {R : Type*} [CommRing R]

def discr (a b c d : R) : R :=
  b^2*c^2-4*a*c^3-4*b^3*d-27*a^2*d^2+18*a*b*c*d

theorem tangent_discr (a b c : R) :
    discr (c^6-a^6) (-3*a^4*b^2) (-3*a^2*b^4) (c^6-b^6) =
    -27*c^12*(a^3-b^3-c^3)*(a^3-b^3+c^3)*
      (a^3+b^3-c^3)*(a^3+b^3+c^3) := by
  unfold discr
  ring

theorem auxiliary {β p q t k r d : R}
    (hβ : β^3+p*β+q=0) (hk : k=t^3+p*t+q)
    (hr : 8*k*r=(p-t^2)^2-8*q*t)
    (hd : 2*d=2*β^2+2*t*β+p-t^2) :
    4*(d^2-k*(2*r-β))=0 := by
  linear_combination 4*(β+2*t)*hβ + 4*β*hk - hr +
    (2*d+2*β^2+2*t*β+p-t^2)*hd

theorem quadratic_identity (β r u : R) :
    (u+β*r^2)^2-β*(u+β*r^2)*(β^2-r^2)+r^2*(β^2-r^2)^2 =
      u^2+(3*β*r^2-β^3)*u+r^6 := by ring

end Algebra

section Residue
variable {K : Type*} [Field K]

theorem recover {β r u p q : K}
    (hβ : β^3+p*β+q=0) (hcop : β^2-r^2≠0)
    (hs : u^2+(q+(p+3*r^2)*β)*u+r^6=0) :
    ∃ h : K, h^2-β*h+r^2=0 ∧ h^3=u := by
  let h := (u+β*r^2)/(β^2-r^2)
  have lin : h*(β^2-r^2)=u+β*r^2 := div_mul_cancel₀ _ hcop
  have quad : h^2-β*h+r^2=0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hcop)
    calc
      _ = (h*(β^2-r^2))^2-β*(h*(β^2-r^2))*(β^2-r^2)+r^2*(β^2-r^2)^2 := by ring
      _ = _ := by rw [lin, quadratic_identity]; linear_combination hs-u*hβ
  exact ⟨h,quad,by linear_combination (h+β)*quad + lin⟩

theorem split {β r u p q a k n d w : K}
    (hw : w≠0) (ha : a≠0) (hk : k≠0) (hn : n≠0) (hd : d≠0)
    (hβ : β^3+p*β+q=0) (hcop : β^2-r^2≠0)
    (hs : u^2+(q+(p+3*r^2)*β)*u+r^6=0)
    (hu : w^3*n^4*k^3*u=a^6) (haux : d^2=k*(2*r-β)) :
    ∃ ρ J : K, ρ^3=n ∧ J^2= -w := by
  obtain ⟨h,quad,hcube⟩ := recover hβ hcop hs
  rw [← hcube] at hu
  have h0 : h≠0 := by
    intro z
    have za : a^6=0 := by rw [← hu,z]; ring
    exact pow_ne_zero 6 ha za
  have dist : k*(h-r)^2+h*d^2=0 := by
    linear_combination k*quad+h*haux
  refine ⟨a^2/(w*k*n*h), w^2*n^2*k^2*h*(h-r)/(a^3*d),?_,?_⟩
  · rw [div_pow,div_eq_iff (pow_ne_zero 3 (mul_ne_zero (mul_ne_zero (mul_ne_zero hw hk) hn) h0))]
    linear_combination -hu
  · rw [div_pow,div_eq_iff (pow_ne_zero 2 (mul_ne_zero (pow_ne_zero 3 ha) hd))]
    linear_combination w^4*n^4*k^3*h^2*dist-w*d^2*hu

end Residue

section Local
variable {R : Type*} [CommRing R]

theorem local_parameters (x L : R) (hx : x^3=0) :
    let p := -3-36*L*x^2
    let q := -2+72*L*x^2
    let k := 5^3+5*p+q
    k=108*(1-L*x^2) ∧ (p-5^2)^2-40*q=8*k := by
  dsimp only
  constructor
  · ring
  · linear_combination 1296*L^2*x*hx

theorem local_ratio (x A L : R) (hx : x^3=0) :
    let p := -3-36*L*x^2
    let q := -2+72*L*x^2
    let u := 1+6*A*x+(15*A^2+3*L)*x^2
    (1-L*x^2)^3*u = (1+A*x)^6 ∧
    u^2+q*u+1 = (36*A^2+72*L)*x^2 ∧
    -(p+3)*u = 36*L*x^2 := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · linear_combination
      (-20*A^3-15*A^4*x-6*A^5*x^2-A^6*x^3-18*A*L-45*A^2*L*x-6*L^2*x+
       18*A*L^2*x^2+45*A^2*L^2*x^3+8*L^3*x^3-6*A*L^3*x^4-
       15*A^2*L^3*x^5-3*L^4*x^5)*hx
  · linear_combination (180*A^3+468*A*L+225*A^4*x+1170*A^2*L*x+225*L^2*x)*hx
  · linear_combination (216*A*L+540*A^2*L*x+108*L^2*x)*hx

end Local

#print axioms tangent_discr
#print axioms auxiliary
#print axioms quadratic_identity
#print axioms recover
#print axioms split
#print axioms local_parameters
#print axioms local_ratio

end ThreeCubesResearch.AGI.Split
