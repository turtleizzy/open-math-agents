import Dec29ICNFlexBase
/-! Simultaneous norm ratios at the marked coordinate of a section. -/
noncomputable section
namespace ThreeCubesResearch.ICN.Section.Flex
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {r : K}
structure Primitive (x y z d : K[X]) : Prop where
  identity : x^3+y^3+z^3=X*d^3
  regular : ∀ p : K[X], Prime p → p ∣ d → p ∣ x → p ∣ y → p ∣ z → False

theorem Primitive.pair (hr : IsPrimitiveRoot r 3) {x y z d : K[X]} (s : Primitive x y z d) (ha : x+y≠0) :
    Split (x+y) := by
  apply split_product hr (S:=x+y+z) (D:=d) (B:=3*((y+z)*(z+x))) ha
  · linear_combination -s.identity
  intro p hp hxy hd hq
  have hz : p ∣ z := by
    apply hp.dvd_of_dvd_pow (n:=3)
    rw [show z^3=X*d^3-(x+y)*(x^2-x*y+y^2) by linear_combination s.identity]
    exact dvd_sub (dvd_mul_of_dvd_right (dvd_pow hd (by decide)) _) (dvd_mul_of_dvd_left hxy _)
  have nz : ¬p ∣ 3 := by
    intro h
    have hu : IsUnit (3:K[X]) := by
      rw [show (3:K[X])=C (3:K) by rw [map_ofNat]]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by norm_num))
    exact hp.not_isUnit (isUnit_of_dvd_unit h hu)
  rcases hp.dvd_mul.mp ((hp.dvd_mul.mp hq).resolve_left nz) with h|h
  · have hy := (dvd_add_left hz).mp h
    exact s.regular p hp hd ((dvd_add_left hy).mp hxy) hy hz
  · have hx := (dvd_add_right hz).mp h
    exact s.regular p hp hd hx ((dvd_add_right hx).mp hxy) hz

def Shares (n x y : K) : Prop :=
  ∃ q a b c d e f : K, x=q*norm n a b c ∧ y=q*norm n d e f


omit [CharZero K] in
theorem Primitive.twist {x y z d : K[X]} (s : Primitive x y z d) (hr : IsPrimitiveRoot r 3) :
    Primitive x (C r*y) z d := by
  have h : (C r)^3 = (1:K[X]) := by rw [←map_pow,hr.pow_eq_one,map_one]
  refine ⟨by rw [mul_pow,h,one_mul,s.identity],?_⟩
  intro p hp hd hx hy hz
  have hu := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (hr.ne_zero (by decide)))
  exact s.regular p hp hd hx ((hp.dvd_mul.mp hy).resolve_left
    (fun g => hp.not_isUnit (isUnit_of_dvd_unit g hu))) hz

omit [CharZero K] in
theorem Shares.mul {n x y u v : K} (h : Shares n x y) (k : Shares n u v) :
    Shares n (x*u) (y*v) := by
  obtain ⟨a,b,c,d,e,f,g,rfl,rfl⟩ := h
  obtain ⟨A,B,C,D,E,F,G,rfl,rfl⟩ := k
  refine ⟨a*A,b*B+n*(c*D+d*C),b*C+c*B+n*d*D,b*D+c*C+d*B,
    e*E+n*(f*G+g*F),e*F+f*E+n*g*G,e*G+f*F+g*E,?_,?_⟩
  · rw [mul_mul_mul_comm,norm_mul]
  · rw [mul_mul_mul_comm,norm_mul]

omit [CharZero K] in
theorem Shares.symm {n x y : K} (h : Shares n x y) : Shares n y x := by
  obtain ⟨a,b,c,d,e,f,g,h,k⟩ := h
  exact ⟨a,e,f,g,b,c,d,k,h⟩

omit [CharZero K] in
theorem Shares.cancel {n x y z : K} (h : Shares n (z*x) (z*y)) (nz : z≠0) :
    Shares n x y := by
  obtain ⟨q,a,b,c,d,e,f,hx,hy⟩ := h
  refine ⟨q/z,a,b,c,d,e,f,?_,?_⟩
  · field_simp
    linear_combination hx
  · field_simp
    linear_combination hy


theorem marked {x y z d : K[X]} (hr : IsPrimitiveRoot r 3) (s : Primitive x y z d)
    (hx : x.eval 0≠0) (hy : y.eval 0=0) (n : K) :
    Shares n (x.eval n+r*y.eval n) (x.eval n+y.eval n) := by
  have n1 : (x+C r*y).eval 0≠0 := by simp [hy,hx]
  have n2 : (x+y).eval 0≠0 := by simp [hy,hx]
  obtain ⟨a,b,c,h⟩ := split_specialize ((s.twist hr).pair hr (fun e=>n1 (by rw [e,Polynomial.eval_zero]))) n
  obtain ⟨l,m,j,k⟩ := split_specialize (s.pair hr (fun e=>n2 (by rw [e,Polynomial.eval_zero]))) n
  specialize h n1
  specialize k n2
  simp only [eval_add,eval_mul,eval_C,hy,mul_zero,add_zero] at h k
  exact ⟨x.eval 0,a,b,c,l,m,j,h,k⟩

theorem value {x y z d : K[X]} (hr : IsPrimitiveRoot r 3)
    (hd : x^3+y^3+z^3=X*d^3) (hx0 : x.eval 0≠0) (hy0 : y.eval 0=0)
    (n a b : K) (u : d.eval n≠0) (e : x.eval n=d.eval n*a) (f : y.eval n=d.eval n*b) :
    Shares n (a+r*b) (a+b) := by
  induction k : d.natDegree using Nat.strong_induction_on generalizing x y z d with
  | h k ih =>
    by_cases hp : Primitive x y z d
    · have h := marked hr hp hx0 hy0 n
      rw [e,f,mul_left_comm r,← mul_add,← mul_add] at h
      exact h.cancel u
    have bad : ¬(∀ p : K[X], Prime p → p ∣ d → p ∣ x → p ∣ y → p ∣ z → False) :=
      fun g => hp ⟨hd,g⟩
    push Not at bad
    obtain ⟨p,hp',⟨w,rfl⟩,⟨q,rfl⟩,⟨t,rfl⟩,⟨s,rfl⟩,_⟩ := bad
    rw [eval_mul] at hx0 hy0 u e f
    rw [eval_mul] at e f
    obtain ⟨pn,wn⟩ := mul_ne_zero_iff.mp u
    obtain ⟨p0,q0⟩ := mul_ne_zero_iff.mp hx0
    have w0 : w≠0 := fun v => wn (by simp [v])
    rw [natDegree_mul hp'.ne_zero w0] at k
    have lh := hp'.irreducible.natDegree_pos
    refine ih _ (show w.natDegree < _ by omega) (x:=q) (y:=t) (z:=s)
      (d:=w) ?_ q0 ((mul_eq_zero.mp hy0).resolve_left p0) wn ?_ ?_ rfl
    · apply mul_left_cancel₀ (pow_ne_zero 3 hp'.ne_zero)
      linear_combination hd
    · exact mul_left_cancel₀ pn (by linear_combination e)
    · exact mul_left_cancel₀ pn (by linear_combination f)

#print axioms Shares.mul
#print axioms marked
#print axioms value
end ThreeCubesResearch.ICN.Section.Flex
