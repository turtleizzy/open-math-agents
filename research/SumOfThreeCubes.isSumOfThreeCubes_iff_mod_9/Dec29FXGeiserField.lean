import Dec29FXGeiserQuad

/-! The signed quartic polynomial and the residue-square identity for an inert cubic prime. -/

namespace ThreeCubesResearch.FX.Geiser
variable {R : Type*} [CommRing R]

def quartic (s t u X : R) : R := X^4-2*s*X^2-8*u*X+s^2-4*t

theorem quartic_iso (r s t X : R) :
    quartic (r^2+s^2+t^2) (r^2*s^2+r^2*t^2+s^2*t^2) (r*s*t) X =
      (X-(r+s+t))*(X-(r-s-t))*(X-(-r+s-t))*(X-(-r-s+t)) := by
  unfold quartic
  ring

theorem quartic_trace {r s t a b c N : R}
    (ha : r^2=a*N) (hb : s^2=b*N) (hc : t^2=c*N) (hu : r*s*t=N^2) :
    quartic ((a+b+c)*N) ((a*b+a*c+b*c)*N^2) (N^2) (r+s+t)=0 := by
  have e := quartic_iso r s t (r+s+t)
  rw [ha,hb,hc,hu,sub_self,zero_mul,zero_mul,zero_mul] at e
  rw [show (a+b+c)*N=a*N+b*N+c*N by ring,
      show (a*b+a*c+b*c)*N^2=a*N*(b*N)+a*N*(c*N)+b*N*(c*N) by ring]
  exact e

theorem norm_sign [IsDomain R] {r s t a b c N : R}
    (ha : r^2=a*N) (hb : s^2=b*N) (hc : t^2=c*N) (hn : N=a*b*c) :
    r*s*t=N^2 ∨ (-r)*(-s)*(-t)=N^2 := by
  have e : (r*s*t)^2 = (N^2)^2 := by
    rw [mul_pow,mul_pow,ha,hb,hc,hn]
    ring
  have f : (r*s*t-N^2)*(r*s*t+N^2)=0 := by linear_combination e
  rcases mul_eq_zero.mp f with h|h
  · exact Or.inl (sub_eq_zero.mp h)
  · right
    linear_combination -h

theorem inert_power (u : R) (p : ℕ) :
    ∃ z, u*(u*u^p*u^(p^2)) = z^2 := by
  have h : ∃ d, p*(p+1)=d+d := by
    rcases Nat.even_or_odd p with ⟨x,hx⟩ | ⟨x,hx⟩
    · exact ⟨x*(p+1),by rw [hx]; ring⟩
    · exact ⟨p*(x+1),by rw [hx]; ring⟩
  obtain ⟨d,hd⟩ := h
  refine ⟨u*u^d, ?_⟩
  have e : p+p^2=d+d := by rw [← hd]; ring
  rw [mul_pow,pow_two (u^d),←pow_add,←e,pow_add]
  ring

theorem column_recovery {A : Triple R → Triple R} (h : quadratic A)
    (x p : Triple R) (s t r : R) (ht : IsUnit t)
    (hp : p=join x (A x) s t) (hf : ∀ i, A p i=r*p i) (i : Fin 3) :
    t*psi A x i = -(b A x)*p i := by
  have e : bracket x (A x) (A p) = 0 := by
    rw [show A p = fun i => r*p i from funext hf,hp]
    simp only [join,bracket]
    ring
  rw [hp,line h] at e
  have f : s*b A x+t*c A x=0 := ht.mul_left_cancel (by rw [e,mul_zero])
  rw [hp,psi]
  simp only [join]
  linear_combination x i * f

#print axioms quartic_iso
#print axioms quartic_trace
#print axioms norm_sign
#print axioms inert_power
#print axioms column_recovery
end ThreeCubesResearch.FX.Geiser
