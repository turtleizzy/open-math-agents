import Mathlib

/-! Extract the polynomial norm forced by a cube root of X modulo f. -/
noncomputable section
namespace ThreeCubesResearch.ICN.Section
open Polynomial

abbrev P := ℚ[X]

def norm {R : Type*} [CommRing R] (n a b c : R) :=
  a^3 + n*b^3 + n^2*c^3 - 3*n*a*b*c

def Split (f : P) : Prop := ∃ (k : ℚ) (a b c : P), f=C k * norm X a b c

theorem norm_mul {R : Type*} [CommRing R] (n a b c d e f : R) :
    norm n a b c * norm n d e f =
      norm n (a*d+n*(b*f+c*e)) (a*e+b*d+n*c*f) (a*f+b*e+c*d) := by
  unfold norm
  ring

theorem norm_divisor {R : Type*} [CommRing R] (u a b c : R) :
    norm (u^3) a b c =
      (a+u*b+u^2*c)*(a^2+u^2*b^2+u^4*c^2-u*a*b-u^2*a*c-u^3*b*c) := by
  unfold norm
  ring

theorem norm_conj {R : Type*} [CommRing R] (u a b c r : R)
    (h : r^2+r+1=0) :
    norm (u^3) a b c =
      (a+u*b+u^2*c)*(a+r*u*b+r^2*u^2*c)*(a+r^2*u*b+r*u^2*c) := by
  have hr : r^2= -r-1 := by linear_combination h
  rw [norm_divisor,hr]
  linear_combination (a+u*b+u^2*c)*(u*b-u^2*c)^2*h

theorem split_mul_cube {f : P} (h : Split f) (g : P) : Split (g^3*f) := by
  obtain ⟨k,a,b,c,rfl⟩ := h
  exact ⟨k,g*a,g*b,g*c,by unfold norm; ring⟩

def pack {K : Type*} [CommRing K] (a b c : K[X]) :=
  a.comp (X^3) + X * b.comp (X^3) + X^2 * c.comp (X^3)

theorem pack_all (g : P) : ∃ a b c, g = pack a b c := by
  induction g using Polynomial.induction_on with
  | C a => exact ⟨C a,0,0,by simp [pack]⟩
  | add p q hp hq =>
    obtain ⟨a,b,c,rfl⟩ := hp
    obtain ⟨d,e,f,rfl⟩ := hq
    refine ⟨a+d,b+e,c+f,?_⟩
    simp only [pack,add_comp]
    ring
  | monomial n a ih =>
    obtain ⟨p,q,r,h⟩ := ih
    refine ⟨X*r,p,q,?_⟩
    rw [pow_succ,← mul_assoc,h]
    simp only [pack,mul_comp,X_comp]
    ring

private theorem rotate (a b c : ℂ[X]) (r : ℂ) (h : r^3=1) :
    (pack a b c).comp (C r * X)=
     a.comp (X^3)+C r*X*b.comp (X^3)+(C r)^2*X^2*c.comp (X^3) := by
  have hr : (C r * X)^3 = (X^3:ℂ[X]) := by rw [mul_pow,← map_pow,h,map_one,one_mul]
  simp only [pack,add_comp,mul_comp,pow_comp,comp_assoc,X_comp,hr,mul_pow]

private theorem conjugates (a b c : ℂ[X]) {r : ℂ} (hr : IsPrimitiveRoot r 3) :
    (norm X a b c).comp (X^3) =
     (pack a b c)*(pack a b c).comp (C r*X)*(pack a b c).comp (C (r^2)*X) := by
  have e := hr.pow_eq_one
  have s : r^2+r+1=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (hr.ne_one (by decide)))
    linear_combination e
  have ee : (r^2)^3=1 := by rw [pow_right_comm,e,one_pow]
  have rs : (C r)^2+C r+1=(0:ℂ[X]) := by
    simpa using congrArg (C : ℂ →+* ℂ[X]) s
  have sq : ((C r)^2)^2=(C r:ℂ[X]) := by
    rw [← map_pow,← map_pow,← pow_mul,show 2*2=3+1 by decide,pow_succ,e,one_mul]
  rw [rotate a b c r e,rotate a b c (r^2) ee,map_pow,sq]
  simp only [norm,add_comp,sub_comp,mul_comp,pow_comp,X_comp,ofNat_comp,Nat.cast_ofNat]
  exact norm_conj X _ _ _ _ rs

theorem norm_pack (a b c : P) (nz : pack a b c ≠ 0) :
    norm X a b c ≠ 0 ∧ (norm X a b c).natDegree = (pack a b c).natDegree := by
  let φ := algebraMap ℚ ℂ
  let g := (pack a b c).map φ
  let F := (norm X a b c).map φ
  have gn : g≠0 := map_ne_zero nz
  obtain ⟨r,hr⟩ : ∃ r : ℂ, IsPrimitiveRoot r 3 :=
    ⟨_,Complex.isPrimitiveRoot_exp 3 (by decide)⟩
  have rn := hr.ne_zero (by decide)
  have h : F.comp (X^3)=g*g.comp (C r*X)*g.comp (C (r^2)*X) := by
    have gdef : g=pack (a.map φ) (b.map φ) (c.map φ) := by simp [g,pack,Polynomial.map_comp]
    have fdef : F=norm X (a.map φ) (b.map φ) (c.map φ) := by simp [F,norm]
    rw [gdef,fdef,conjugates _ _ _ hr]
  have aux (s : ℂ) (hs : s≠0) : g.comp (C s*X)≠0 := by
    intro he
    have hh := ((comp_eq_zero_iff.mp he).resolve_left gn).2
    have := congrArg natDegree hh
    rw [natDegree_C_mul hs,natDegree_X,natDegree_C] at this
    omega
  have hn := mul_ne_zero (mul_ne_zero gn (aux r rn)) (aux _ (pow_ne_zero 2 rn))
  refine ⟨?_,?_⟩
  · intro eq
    apply hn
    rw [←h]
    simp [F,eq]
  have deg := congrArg natDegree h
  rw [natDegree_comp,natDegree_pow,natDegree_X,
    natDegree_mul (mul_ne_zero gn (aux r rn)) (aux _ (pow_ne_zero 2 rn)),
    natDegree_mul gn (aux r rn),natDegree_comp,natDegree_comp,
    natDegree_C_mul rn,natDegree_C_mul (pow_ne_zero 2 rn),natDegree_X] at deg
  dsimp only [F,g] at deg
  rw [natDegree_map,natDegree_map] at deg
  omega

theorem split_root {f : P} (hf : f ≠ 0) (w : AdjoinRoot f)
    (hw : w^3=AdjoinRoot.root f) : Split f := by
  let pb := AdjoinRoot.powerBasis hf
  let : Module.Finite ℚ (AdjoinRoot f) := pb.finite
  have hn := minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R:=ℚ) w)
  have bound := minpoly.natDegree_le (A:=ℚ) w
  rw [pb.finrank,AdjoinRoot.powerBasis_dim] at bound
  have hz := minpoly.aeval ℚ w
  obtain ⟨a,b,c,h⟩ := pack_all (minpoly ℚ w)
  rw [h] at hn bound hz
  have ⟨nne,ndeg⟩ := norm_pack a b c hn
  have dv : f ∣ norm X a b c := by
    apply AdjoinRoot.mk_eq_zero.mp
    simp only [pack,map_add,map_mul,map_pow,aeval_X,aeval_comp] at hz
    rw [←AdjoinRoot.aeval_eq]
    simp only [norm,map_add,map_mul,map_pow,map_sub,aeval_X,map_ofNat,←hw]
    change norm (w^3) (aeval (w^3) a) (aeval (w^3) b) (aeval (w^3) c) = 0
    rw [norm_divisor,hz,zero_mul]
  have ass := (associated_of_dvd_of_natDegree_le dv nne (ndeg.le.trans bound)).symm
  obtain ⟨u,hu⟩ := ass
  obtain ⟨k,_,hk⟩ := Polynomial.isUnit_iff.mp u.isUnit
  exact ⟨k,a,b,c,by rw [hk,mul_comm,hu]⟩

#print axioms norm_mul
#print axioms norm_pack
#print axioms split_root
end ThreeCubesResearch.ICN.Section
