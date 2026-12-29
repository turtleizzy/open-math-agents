import Dec29SevenAdjugate

/-! Finite form of the local phase test in Dec29FXLog.md.
Here D is the auxiliary denominator and d the fixed denominator of
the rational center A/d. All Taylor hypotheses are finite congruences. -/

namespace ThreeCubesResearch.FX.Log
open Stride QuadLift Seven

def liftV (n d D G t m j k : ℤ) (A : Vec) : Vec :=
  adj n d A (D*G*m) (D*G*(t*m+D*j)) k

def alpha (A R : Vec) : ℤ := -A 0^2*R 0-A 1^2*R 1
def beta (n d : ℤ) (A R : Vec) : ℤ :=
  -A 0^2*A 1*R 0+(A 0^2*A 0-n*d^3)*R 1

variable {n d D G t m j k h s f : ℤ} {A U T v : Vec} {B g : ℕ}

theorem dot_formula (n d D G t m j k : ℤ) (A R : Vec) :
    dot (liftV n d D G t m j k A) R =
      D*G*(m*alpha A R+(t*m+D*j)*beta n d A R)+A 0^2*A 2*k*polar R A := by
  simp [liftV,adj,dot,alpha,beta,polar]
  ring

structure LocalChart (B : ℕ) (n d D t h s f : ℤ) (A U : Vec) : Prop where
  unit : IsCoprime (B:ℤ) h
  first : (D*B) ∣ polar (axis n d A) U - D*h
  second : (D*B) ∣ polar (QuadLift.base A) U - D*h*(t+D*s)
  third : (B:ℤ) ∣ U 2^2 - h*f

theorem parallel_B (ch : LocalChart B n d D t h s f A U)
    (level : cube A=n*d^3) (nz : D ≠ 0)
    (pair : (B:ℤ) ∣ j-s*m) (mul : (B:ℤ) ∣ k-G*m*f) :
    Seven.parallel B (liftV n d D G t m j k A) U := by
  have first := ch.first
  obtain ⟨o,ho⟩ := first
  obtain ⟨p,hp⟩ := ch.second
  obtain ⟨q,hq⟩ := ch.third
  obtain ⟨z,hz⟩ := pair
  obtain ⟨w,hw⟩ := mul
  have x : (D*B) ∣ polar (axis n d A) U*(D*G*(t*m+D*j))-
      D*G*m*polar (QuadLift.base A) U := by
    refine ⟨D*G*((t*m+D*j)*o-m*p+D*h*z),?_⟩
    linear_combination (D*G*(t*m+D*j))*ho-D*G*m*hp+D^3*G*h*hz
  have y : (D*B) ∣ polar (axis n d A) U*k-D*G*m*U 2^2 := by
    refine ⟨o*k-G*m*q+h*w,?_⟩
    linear_combination k*ho-D*G*m*hq+D*h*hw
  obtain ⟨r,r',e⟩ := ch.unit
  refine ⟨r'*(A 0^2*A 2^3*G*m),?_⟩
  intro i
  obtain ⟨l,hl⟩ := adj_right level x y i
  let v := liftV n d D G t m j k A
  change polar (axis n d A) U*v i-A 0^2*A 2^3*(D*G)*m*U i^2=D*B*l at hl
  have hi : h*v i-A 0^2*A 2^3*G*m*U i^2=B*(l-o*v i) := by
    apply mul_left_cancel₀ nz
    linear_combination hl-v i*ho
  change (B:ℤ) ∣ v i - _
  refine ⟨r'*(l-o*v i)+r*v i,?_⟩
  linear_combination r'*hi-v i*e

theorem center_line (n d D t m j k : ℤ) (A : Vec) (hg : (g:ℤ) ∣ G) :
    Seven.parallel g (liftV n d D G t m j k A) A := by
  obtain ⟨r,hr⟩ := hg
  refine ⟨A 0^2*A 2*k,?_⟩
  intro i
  rw [hr]
  fin_cases i
  · exact ⟨-D*r*A 0^2*(m+A 1*(t*m+D*j)),by simp [liftV,adj]; ring⟩
  · exact ⟨D*r*(-A 1^2*m+(A 0^2*A 0-n*d^3)*(t*m+D*j)),by simp [liftV,adj]; ring⟩
  · exact ⟨0, by simp [liftV,adj]⟩

theorem center_divides (l : Seven.parallel g v A)
    (eq : cube A=n*d^3) (ht : (g:ℤ)^2 ∣ cube T-n) (ha : Same g (d • T) A) :
    (g:ℤ)^2 ∣ 3*dot v (d • T-A) := by
  have t : (g:ℤ)^2 ∣ cube (d • T)-n*d^3 := by
    rw [cube_scale,show d^3*cube T-n*d^3=d^3*(cube T-n) by ring]
    exact dvd_mul_of_dvd_right ht _
  have a : (g:ℤ)^2 ∣ cube A-n*d^3 := by rw [eq,sub_self];exact dvd_zero _
  have h : ∀ i, (g:ℤ) ∣ (d • T) i-A i := fun i => (ha i).symm.dvd
  have p := dot_diff l h a t
  rw [show 3*dot v (d • T-A) = -(3*(dot v A-dot v (d • T))) by simp [dot];ring]
  exact dvd_neg.mpr p

theorem phase {H : ℤ}
    (l : Seven.parallel B (liftV n d D G t m j k A) U)
    (hu : (B:ℤ)^2 ∣ cube U-n) (ht : (B:ℤ)^2 ∣ cube T-n) (hs : Same B U T)
    (plane : (B:ℤ)^2 ∣ polar (d • U-A) A)
    (tay : (B:ℤ)^2 ∣ m*H-
      (m*(alpha A (d • U-A)+(t+D*s)*beta n d A (d • U-A))+
        (j-s*m)*D*beta n d A (d • U-A))) :
    (B:ℤ)^2 ∣ 3*dot (liftV n d D G t m j k A) (d • T-A)-3*D*G*m*H := by
  let v := liftV n d D G t m j k A
  have p := dot_diff l (fun i => (hs i).dvd) hu ht
  obtain ⟨o,ho⟩ := p
  obtain ⟨q,hq⟩ := plane
  obtain ⟨r,hr⟩ := tay
  have h : dot v (d • T-A)=dot v (d • U-A)-d*(dot v U-dot v T) := by
    simp [dot]; ring
  change (B:ℤ)^2 ∣ 3*dot v (d • T-A)-3*D*G*m*H
  change 3*(dot v U-dot v T)=_ at ho
  rw [h,show dot v (d • U-A)=_ from dot_formula n d D G t m j k A (d • U-A)]
  refine ⟨-d*o-3*D*G*r+3*A 0^2*A 2*k*q,?_⟩
  linear_combination -d*ho-3*D*G*hr+3*A 0^2*A 2*k*hq

theorem force_size {Q z L r : ℤ} (hg : (g:ℤ)^2 ∣ 3*z)
    (hb : (B:ℤ)^2 ∣ 3*z-Q)
    (inv : (B:ℤ)^2 ∣ r*(g:ℤ)-1)
    (large : ∀ i : ℤ, (B:ℤ)^2 < L*|Q*r^2-(B:ℤ)^2*i|)
    (gpos : 0<g) :
    ((B:ℤ)*g)^2 < 3*L*|z| := by
  obtain ⟨w,hw⟩ := hg
  obtain ⟨x,hx⟩ := hb
  obtain ⟨u,hu⟩ := inv
  have h : Q*r^2-(B:ℤ)^2*(w*u*(r*g+1)-x*r^2)=w := by
    linear_combination r^2*hw-r^2*hx+w*(r*g+1)*hu
  have k := large (w*u*(r*g+1)-x*r^2)
  rw [h] at k
  have m := mul_lt_mul_of_pos_right k (show (0:ℤ)<(g:ℤ)^2 by positivity)
  have hh := congrArg abs hw
  rw [abs_mul,abs_mul,abs_of_pos (by decide : (0:ℤ)<3),abs_of_nonneg (sq_nonneg (g:ℤ))] at hh
  linear_combination m-L*hh

#print axioms dot_formula
#print axioms parallel_B
#print axioms center_line
#print axioms center_divides
#print axioms phase
#print axioms force_size

end ThreeCubesResearch.FX.Log
