import Dec27IDRadialOrbit
import CollinearMarkDivision

/-! The normalized polar update is the x³-coordinate of doubling on a
Mordell curve. The short model and the order-two test are from
CollinearMarkDivision. See also the wiki entries LargeMordell.follows_double
for the point-tracking pattern and MordellWeilSeven.tangent for the
doubling formula at a fixed coefficient. -/
namespace ThreeCubesResearch.ID.Radial
open WeierstrassCurve.Affine CollinearMarkDivision

variable {K : Type} [Field K] [DecidableEq K] {m l m' l' b x y : K}

def Tracks (m l : K) {b : K} (P : (short b).Point) :=
  ∃ (x y : K) (h : (short b).Nonsingular x y),
    P=Point.some x y h ∧ (4*m+5*l)*x^3= -4*(m-l)*b

omit [DecidableEq K] in
private theorem nine (h3 : (3:K)≠0) : (9:K)≠0 := by
  rw [show (9:K)=(3:K)^2 by ring]
  exact pow_ne_zero 2 h3

omit [DecidableEq K] in
private theorem four (h2 : (2:K)≠0) : (4:K)≠0 := by
  rw [show (4:K)=(2:K)^2 by ring]
  exact pow_ne_zero 2 h2

omit [DecidableEq K] in
theorem seed (h2 : (2:K)≠0) (h3 : (3:K)≠0) (hl : l≠0)
    (hm : m-l≠0) (hc : 4*m+5*l≠0) : ∃ b : K, b≠0 ∧ ∃ P : (short b).Point, Tracks m l P := by
  let a := -4*(m-l)
  let c := 4*m+5*l
  let d := 9*l
  let b := a^2*d^3*c
  let x := a*d
  let y := a*d^2
  have ha : a≠0 := mul_ne_zero (neg_ne_zero.mpr (four h2)) hm
  have hd : d≠0 := mul_ne_zero (nine h3) hl
  have hb : b≠0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 3 hd)) hc
  have hy : y≠0 := mul_ne_zero ha (pow_ne_zero 2 hd)
  have eq : y^2=x^3+b := by unfold x y b a c d; ring
  have ns : (short b).Nonsingular x y := by
    rw [nonsingular_iff',equation_iff]
    simp only [short,mul_zero,zero_mul,add_zero,zero_sub,neg_ne_zero]
    exact ⟨eq,.inr (mul_ne_zero h2 hy)⟩
  refine ⟨b,hb,Point.some x y ns,x,y,ns,rfl,?_⟩
  unfold x b a c
  ring

theorem tangent_coordinate (h2 : (2:K)≠0) (h : (short b).Nonsingular x y)
    (hy : y≠0) (he : (4*m+5*l)*x^3= -4*(m-l)*b) :
    l*(short b).addX x x ((short b).slope x x y y)= -(m+l)*x := by
  have eq : y^2=x^3+b := by simpa [equation_iff,short] using h.1
  have nonvert : y≠(short b).negY x y := by
    intro e
    simp [negY,short] at e
    exact (mul_ne_zero h2 hy) (by linear_combination e)
  rw [slope_of_Y_ne rfl nonvert]
  simp only [short,addX,negY,zero_mul,mul_zero,sub_zero,add_zero,sub_neg_eq_add,←two_mul]
  have dy := mul_ne_zero h2 hy
  field_simp [dy]
  linear_combination x*he+4*x*(m-l)*eq

theorem double {P : (short b).Point} (h2 : (2:K)≠0) (h3 : (3:K)≠0) (hb : b≠0)
    (hl : l≠0) (h : Tracks m l P)
    (hf : 4*m'+5*l'=9*l^3*(4*m+5*l))
    (hg : m'-l'= -9*(m-l)*(m+l)^3) :
    Tracks m' l' ((2:ℕ) • P) := by
  obtain ⟨x,y,ns,rfl,he⟩ := h
  have eq : y^2=x^3+b := by simpa [equation_iff,short] using ns.1
  have hy : y≠0 := by
    intro z
    rw [z] at eq
    exact (mul_ne_zero (mul_ne_zero (nine h3) hl) hb)
      (by linear_combination -(4*m+5*l)*eq-he)
  have nonvert : y≠(short b).negY x y := by
    intro e
    simp [negY,short] at e
    exact (mul_ne_zero h2 hy) (by linear_combination e)
  rw [two_nsmul,Point.add_self_of_Y_ne nonvert]
  refine ⟨_,_,_,rfl,?_⟩
  rw [hf,hg]
  have cube := congrArg (fun v : K => v^3) (tangent_coordinate h2 ns hy he)
  linear_combination 9*(4*m+5*l)*cube - 9*(m+l)^3*he

theorem order_at_pole {P : (short b).Point} (h2 : (2:K)≠0) (hm : m≠0)
    (h : Tracks m 0 P) : addOrderOf P=2 := by
  obtain ⟨x,y,ns,rfl,he⟩ := h
  have eq : y^2=x^3+b := by simpa [equation_iff,short] using ns.1
  apply (order_two h2 ns).2
  apply eq_zero_of_pow_eq_zero (n:=2)
  apply (mul_eq_zero.mp (show (4*m)*y^2=0 from ?_)).resolve_left (mul_ne_zero (four h2) hm)
  linear_combination 4*m*eq+he

#print axioms seed
#print axioms tangent_coordinate
#print axioms double
#print axioms order_at_pole

end ThreeCubesResearch.ID.Radial
