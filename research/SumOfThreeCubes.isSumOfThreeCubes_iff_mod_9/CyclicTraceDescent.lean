import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Cyclic cubic descent on a fixed coordinate-sum plane

For a triple of coordinate sum A, put U=A−x, V=A−y, W=A−z. Then
U+V+W=2A and UVW=(A³−n)/3. The cubic with roots U,V,W has the form
T³−aT²+bT−k. For a cyclic triple its discriminant is a rational square.
The formulas below descend such a triple to a rational point on the same
plane, and give a sufficient integer divisibility condition. They also
describe the image through a rational cube condition on U/V.
-/

namespace ThreeCubesResearch.CyclicTraceDescent

def hess {R : Type*} [CommRing R] (a b : R) := a^2-3*b
def normFactor {R : Type*} [CommRing R] (a b k : R) := a^3*k-9*a*b*k+b^3+27*k^2
def discr {R : Type*} [CommRing R] (a b k : R) := a^2*b^2-4*b^3-4*a^3*k-27*k^2+18*a*b*k

/-- Lagrange resolvents give coordinates with sum a and product k. -/
theorem resolvent {a b k d : ℚ} (h : d^2=discr a b k)
    (hh : hess a b ≠ 0) (hn : normFactor a b k ≠ 0) :
    let U := (a*b-9*k-d)^3 / (8*hess a b*normFactor a b k)
    let V := (a*b-9*k+d)^3 / (8*hess a b*normFactor a b k)
    let W := k*(hess a b)^2 / normFactor a b k
    U+V+W=a ∧ U*V=normFactor a b k/(hess a b)^2 ∧ U*V*W=k := by
  intro U V W
  have prod : (a*b-9*k-d)*(a*b-9*k+d)=4*normFactor a b k := by
    unfold discr at h
    unfold normFactor
    linear_combination -h
  have sum : (a*b-9*k-d)^3+(a*b-9*k+d)^3+8*k*(hess a b)^3 =
      8*a*hess a b*normFactor a b k := by
    unfold discr at h
    unfold hess normFactor
    linear_combination 6*(a*b-9*k)*h
  have p : U*V=normFactor a b k/(hess a b)^2 := by
    dsimp [U,V]
    rw [div_mul_div_comm,←mul_pow,prod]
    field_simp
    ring
  refine ⟨?_,p,?_⟩
  · dsimp [U,V,W]
    field_simp [hh,hn]
    linear_combination sum
  · rw [p]
    dsimp [W]
    field_simp

private theorem integer_pair {u v : ℚ} {a b : ℤ} (hs : u+v=(a:ℚ)) (hp : u*v=(b:ℚ)) :
    ∃ U V : ℤ, (U:ℚ)=u ∧ (V:ℚ)=v := by
  let P := (Polynomial.X:Polynomial ℤ)^2 + (Polynomial.C (-a)*Polynomial.X + Polynomial.C b)
  have mon : P.Monic := Polynomial.monic_X_pow_add (by compute_degree; norm_num)
  have root : Polynomial.aeval u P=0 := by
    simp [P]
    linear_combination u*hs-hp
  obtain ⟨U,hu,_⟩ := exists_integer_of_is_root_of_monic mon root
  refine ⟨U,a-U,?_,?_⟩
  · exact hu.symm
  · push_cast
    change (a:ℚ)-(U:ℚ)=v
    change u=(U:ℚ) at hu
    rw [←hu,←hs]
    ring


/-- This divisibility condition is sufficient for a cyclic cubic to yield an
integer triple of target n. Here m is the product of the first two descended
pair sums, and W is the third pair sum. -/
theorem integral_descent {n A b k d m W : ℤ} (na : A^3-3*k=n)
    (ds : d^2=discr (2*A) b k) (hh : hess (2*A) b≠0)
    (hn : normFactor (2*A) b k≠0)
    (divis : normFactor (2*A) b k=(hess (2*A) b)^2*m) (kw : k=m*W) :
    ∃ x y z : ℤ, x^3+y^3+z^3=n ∧ x+y+z=A := by
  let a : ℚ := 2*(A:ℚ)
  let H := hess a (b:ℚ)
  let N := normFactor a (b:ℚ) (k:ℚ)
  have hH : H≠0 := by dsimp [H,a,hess]; unfold hess at hh; exact_mod_cast hh
  have hN : N≠0 := by dsimp [N,a,normFactor]; unfold normFactor at hn; exact_mod_cast hn
  have dm : N=H^2*(m:ℚ) := by
    change normFactor (2*(A:ℚ)) b k=(hess (2*(A:ℚ)) b)^2*(m:ℚ)
    simp only [hess,normFactor] at divis ⊢
    exact_mod_cast divis
  have dk : (k:ℚ)=(m:ℚ)*W := by exact_mod_cast kw
  have hd : (d:ℚ)^2=discr a (b:ℚ) (k:ℚ) := by
    unfold a discr
    unfold discr at ds
    exact_mod_cast ds
  obtain ⟨su,pr,_⟩ := resolvent hd hH hN
  let U := (a*(b:ℚ)-9*(k:ℚ)-(d:ℚ))^3/(8*H*N)
  let V := (a*(b:ℚ)-9*(k:ℚ)+(d:ℚ))^3/(8*H*N)
  change U+V+(k:ℚ)*H^2/N=a at su
  change U*V=N/H^2 at pr
  have es : U+V=(2*A-W:ℤ) := by
    have eq : (k:ℚ)*H^2/N=(W:ℚ) := by apply (div_eq_iff hN).2; rw [dk,dm]; ring
    rw [eq] at su
    push_cast
    exact eq_sub_of_add_eq su
  have ep : U*V=(m:ℚ) := by rw [pr,dm]; field_simp
  obtain ⟨u,v,hu,hv⟩ := integer_pair es ep
  have zs : u+v=2*A-W := by rw [←hu,←hv] at es; exact_mod_cast es
  have zp : u*v=m := by rw [←hu,←hv] at ep; exact_mod_cast ep
  use A-u,A-v,A-W
  constructor
  · have hW : W=2*A-u-v := by omega
    rw [hW] at kw ⊢
    rw [←zp] at kw
    rw [←na,kw]
    ring
  · omega

/-- Any output with nonzero second pair sum has cube ratio U/V. -/
theorem cube_ratio (a b k d : ℚ) (ht : a*b-9*k+d≠0)
    (hh : hess a b≠0) (hn : normFactor a b k≠0) :
    ((a*b-9*k-d)^3 / (8*hess a b*normFactor a b k)) /
      ((a*b-9*k+d)^3 / (8*hess a b*normFactor a b k)) =
      ((a*b-9*k-d)/(a*b-9*k+d))^3 := by
  field_simp

/-- An explicit inverse from integral pair sums U=c r³ and V=c s³. -/
theorem inverse_resolvent (c r s W : ℤ) :
    let a := c*r^3+c*s^3+W
    let k := c^2*r^3*s^3*W
    let M := c*r*s*(r+s)
    let b := M*a+9*c^2*r^3*s^3-3*M^2
    let H := hess a b
    discr a b k=(H*c*r*s*(s-r))^2 ∧ normFactor a b k=H^2*(c^2*r^3*s^3) := by
  simp only [hess,discr,normFactor]
  constructor <;> ring

/-- One infinite family in the residue class 6 modulo 9 obtained from the
resolvent. Its cyclic cubics have coefficients a=6t, b=12t−84, k=−48t−56. -/
theorem family (t : ℤ) :
    ∃ x y z : ℤ, x^3+y^3+z^3=27*t^3+144*t+168 ∧ x+y+z=3*t := by
  have hi := inverse_resolvent 1 1 (-2) (6*t+7)
  have hpoly : hess (6*t) (12*t-84)=36*(t^2-t+7) := by unfold hess; ring
  have hh : hess (6*t) (12*t-84)≠0 := by
    rw [hpoly]
    intro h
    have pos : 0 < 4*(t^2-t+7) := by nlinarith [sq_nonneg (2*t-1)]
    omega
  have h1 : 1*1^3+1*(-2)^3+(6*t+7)=6*t := by ring
  have h2 : 1^2*1^3*(-2)^3*(6*t+7)=(-48*t-56) := by ring
  have h3 : (1*1*(-2)*(1+-2))*(6*t)+9*1^2*1^3*(-2)^3-3*(1*1*(-2)*(1+-2))^2=12*t-84 := by ring
  dsimp only at hi
  rw [h1,h2,h3] at hi
  have na : (3*t)^3-3*(-48*t-56)=27*t^3+144*t+168 := by ring
  have dm : normFactor (6*t) (12*t-84) (-48*t-56)=(hess (6*t) (12*t-84))^2*(-8) := by
    convert hi.2 using 1
    ring
  have ne : normFactor (6*t) (12*t-84) (-48*t-56)≠0 := by rw [dm]; exact mul_ne_zero (pow_ne_zero _ hh) (by decide)
  have h6 : 2*(3*t)=6*t := by ring
  apply integral_descent (A:=3*t) (b:=12*t-84) (d:=hess (6*t) (12*t-84)*1*1*(-2)*((-2)-1)) (W:=6*t+7) na
  · rw [h6]; exact hi.1.symm
  · simpa only [h6] using hh
  · simpa only [h6] using ne
  · simpa only [h6] using dm
  · ring

/-- The chart at 114 yields a nonintegral rational point on the plane of sum 3. -/
theorem rational_114 :
    (47/21:ℚ)^3 + (85/12:ℚ)^3 + (-177/28:ℚ)^3=114 ∧
    (47/21:ℚ) + (85/12:ℚ) + (-177/28:ℚ)=3 := by norm_num

#print axioms integral_descent
#print axioms inverse_resolvent
#print axioms rational_114
#print axioms family
#print axioms cube_ratio

end ThreeCubesResearch.CyclicTraceDescent
