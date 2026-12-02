import Mathlib.Tactic

/-! Explicit rational inverse maps between w³+z³=cz+e and the indicated
    short Weierstrass equation, on the affine opens where the pair sum is nonzero. -/
namespace ThreeCubesResearch.AffineTargetJacobian

variable {K : Type*} [Field K] [CharZero K]

def delta (c e : K) := 4*c^3-27*e^2
def quartic (c e s : K) := c^2+12*e*s+6*c*s^2-3*s^4
def quad (c h s u : K) := (u^2+3)*s^2-2*h*u*s+h^2-6*c-2*c*u

def vOf (c w z : K) := 3*(w+z)*(w-z)+c
def uOf (c h s v : K) := (v+c+h*s)/s^2
def xOf (c u : K) := 2*c*(u+1)
def yOf (c h s u : K) := 2*c*((u^2+3)*s-h*u)
def uBack (c X : K) := X/(2*c)-1
def sBack (c h X Y : K) := (Y/(2*c)+h*uBack c X)/((uBack c X)^2+3)
def vBack (c h s u : K) := s^2*u-c-h*s
def wBack (c s v : K) := (s+(v-c)/(3*s))/2
def zBack (c s v : K) := (s-(v-c)/(3*s))/2

omit [CharZero K] in
theorem quartic_identity (c e w z : K) :
    (vOf c w z)^2-quartic c e (w+z) = 12*(w+z)*(w^3+z^3-c*z-e) := by
  dsimp [vOf,quartic]; ring

omit [CharZero K] in
private theorem quad_identity (c e h s u : K) :
    (vBack c h s u)^2-quartic c e s =
      s^2*quad c h s u + 2*s*(c*h-6*e) := by
  dsimp [vBack,quartic,quad]; ring

omit [CharZero K] in
theorem weierstrass_identity (c e h s u : K) :
    (yOf c h s u)^2-(xOf c u)^3-16*delta c e =
      4*c^2*(u^2+3)*quad c h s u-12*(c*h-6*e)*(c*h+6*e) := by
  dsimp [xOf,yOf,delta,quad]; ring

theorem recover_parameters {c : K} (hc : c≠0) (h s u : K) (den : u^2+3≠0) :
    uBack c (xOf c u)=u ∧ sBack c h (xOf c u) (yOf c h s u)=s := by
  have hu : uBack c (xOf c u)=u := by
    dsimp [uBack,xOf]; field_simp; ring
  refine ⟨hu,?_⟩
  unfold sBack
  rw [hu]
  dsimp [yOf]; field_simp; ring

theorem recover_weierstrass {c : K} (hc : c≠0) (h X Y : K) (den : (uBack c X)^2+3≠0) :
    xOf c (uBack c X)=X ∧ yOf c h (sBack c h X Y) (uBack c X)=Y := by
  constructor
  · dsimp [xOf,uBack]; field_simp; ring
  · unfold sBack yOf
    field_simp
    ring

theorem recover_source {c w z : K} (hs : w+z≠0) (h : K) :
    let s := w+z
    let u := uOf c h s (vOf c w z)
    wBack c s (vBack c h s u)=w ∧ zBack c s (vBack c h s u)=z := by
  dsimp [wBack,zBack,vBack,uOf,vOf]
  constructor <;> field_simp <;> ring

omit [CharZero K] in
private theorem recover_quartic {c h s v : K} (hs : s≠0) :
    vBack c h s (uOf c h s v)=v := by
  dsimp [vBack,uOf]; field_simp; ring

theorem forward {c e w z : K} (hc : c≠0) (hs : w+z≠0)
    (src : w^3+z^3=c*z+e) :
    let h := 6*e/c
    let s := w+z
    let u := uOf c h s (vOf c w z)
    (yOf c h s u)^2=(xOf c u)^3+16*delta c e := by
  let h := 6*e/c
  let s := w+z
  let u := uOf c h s (vOf c w z)
  have ch : c*h=6*e := by dsimp [h]; field_simp
  have qi := quad_identity c e h s u
  rw [show vBack c h s u = vOf c w z from recover_quartic hs] at qi
  have qv := quartic_identity c e w z
  rw [src] at qv
  have qeq : quad c h s u=0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hs)
    dsimp [s] at qi ⊢
    linear_combination qv-qi-2*(w+z)*ch
  change (yOf c h s u)^2=(xOf c u)^3+16*delta c e
  have eq := weierstrass_identity c e h s u
  rw [qeq,ch] at eq
  linear_combination eq

theorem inverse {c e X Y : K} (hc : c≠0)
    (dst : Y^2=X^3+16*delta c e)
    (hs : sBack c (6*e/c) X Y≠0) :
    let h := 6*e/c
    let u := uBack c X
    let s := sBack c h X Y
    let v := vBack c h s u
    (wBack c s v)^3+(zBack c s v)^3=c*(zBack c s v)+e := by
  let h := 6*e/c
  let u := uBack c X
  let s := sBack c h X Y
  let v := vBack c h s u
  have ch : c*h=6*e := by dsimp [h]; field_simp
  have du : u^2+3≠0 := by
    intro hz
    apply hs
    change (Y/(2*c)+h*u)/(u^2+3)=0
    rw [hz,div_zero]
  obtain ⟨rx,ry⟩ := recover_weierstrass hc h X Y du
  have wei := weierstrass_identity c e h s u
  change xOf c u=X at rx
  change yOf c h s u=Y at ry
  rw [rx,ry,ch] at wei
  have den : 4*c^2*(u^2+3)≠0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hc)) du
  have qeq : quad c h s u=0 := by
    apply mul_left_cancel₀ den
    linear_combination dst-wei
  have qi := quad_identity c e h s u
  rw [qeq,ch] at qi
  have rsum : wBack c s v+zBack c s v=s := by dsimp [wBack,zBack]; ring
  have rv : vOf c (wBack c s v) (zBack c s v)=v := by
    unfold vOf
    rw [rsum]
    have sns : s≠0 := hs
    dsimp [wBack,zBack]
    field_simp
    ring
  have fin := quartic_identity c e (wBack c s v) (zBack c s v)
  rw [rsum,rv] at fin
  change (wBack c s v)^3+(zBack c s v)^3=c*(zBack c s v)+e
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (12:K)≠0) hs)
  change (12*s)*_= (12*s)*_
  linear_combination qi-fin

theorem recover_source_parameters {c h s : K} (hs : s≠0) (u v : K) :
    wBack c s v+zBack c s v=s ∧
    vOf c (wBack c s v) (zBack c s v)=v ∧ uOf c h s (vBack c h s u)=u := by
  have hsum : wBack c s v+zBack c s v=s := by dsimp [wBack,zBack]; ring
  refine ⟨hsum,?_,?_⟩
  · unfold vOf
    rw [hsum]
    dsimp [wBack,zBack]
    field_simp
    ring
  · dsimp [uOf,vBack]; field_simp; ring

def forwardMap (c e : K) (P : K × K) : K × K :=
  let h := 6*e/c
  let s := P.1+P.2
  let u := uOf c h s (vOf c P.1 P.2)
  (xOf c u,yOf c h s u)

def inverseMap (c e : K) (P : K × K) : K × K :=
  let h := 6*e/c
  let s := sBack c h P.1 P.2
  let v := vBack c h s (uBack c P.1)
  (wBack c s v,zBack c s v)

theorem inverse_forward {c e w z : K} (hc : c≠0) (hs : w+z≠0)
    (hd : (uOf c (6*e/c) (w+z) (vOf c w z))^2+3≠0) :
    inverseMap c e (forwardMap c e (w,z))=(w,z) := by
  let h := 6*e/c
  let s := w+z
  let u := uOf c h s (vOf c w z)
  let X := xOf c u
  let Y := yOf c h s u
  obtain ⟨hu,ht⟩ := recover_parameters hc h s u hd
  change uBack c X=u at hu
  change sBack c h X Y=s at ht
  change (wBack c (sBack c h X Y) (vBack c h (sBack c h X Y) (uBack c X)),
    zBack c (sBack c h X Y) (vBack c h (sBack c h X Y) (uBack c X)))=(w,z)
  rw [ht,hu]
  exact Prod.ext (recover_source hs h).1 (recover_source hs h).2

theorem forward_inverse {c e X Y : K} (hc : c≠0) (hs : sBack c (6*e/c) X Y≠0) :
    forwardMap c e (inverseMap c e (X,Y))=(X,Y) := by
  let h := 6*e/c
  let s := sBack c h X Y
  let u := uBack c X
  let v := vBack c h s u
  let w := wBack c s v
  let z := zBack c s v
  have rs := recover_source_parameters (c := c) (h := h) (s := s) hs u v
  change w+z=s ∧ vOf c w z=v ∧ uOf c h s v=u at rs
  change (xOf c (uOf c h (w+z) (vOf c w z)),yOf c h (w+z) (uOf c h (w+z) (vOf c w z)))=(X,Y)
  rw [rs.1,rs.2.1,rs.2.2]
  have den : u^2+3≠0 := by
    intro hz
    apply hs
    change (Y/(2*c)+h*u)/(u^2+3)=0
    rw [hz,div_zero]
  exact Prod.ext (recover_weierstrass hc h X Y den).1 (recover_weierstrass hc h X Y den).2

#print axioms inverse_forward
#print axioms forward_inverse
#print axioms recover_source_parameters
#print axioms quartic_identity
#print axioms weierstrass_identity
#print axioms recover_parameters
#print axioms recover_weierstrass
#print axioms recover_source
#print axioms forward
#print axioms inverse
end ThreeCubesResearch.AffineTargetJacobian
