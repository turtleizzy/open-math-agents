import Dec30NXStepDiv

/-! A primitive flag forces divisibility in the multiplier itself. -/

namespace ThreeCubesResearch.NX
open NormGrid EisensteinResidual FX.Unitary

set_option maxHeartbeats 2000000

section
variable {R : Type*} [CommRing R]

theorem combine3 {g t x y z v : R} (hx : g ∣ t*x) (hy : g ∣ t*y) (hz : g ∣ t*z)
    (a b c : R) (h : v=a*x+b*y+c*z) : g ∣ t*v := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  obtain ⟨k,hk⟩ := hz
  refine ⟨a*i+b*j+c*k,?_⟩
  linear_combination t*h+a*hi+b*hj+c*hk

theorem combine2 {g t x y v : R} (hx : g ∣ t*x) (hy : g ∣ t*y)
    (a b : R) (h : v=a*x+b*y) : g ∣ t*v := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  refine ⟨a*i+b*j,?_⟩
  linear_combination t*h+a*hi+b*hj

theorem combine_phase {g t A B C a b c l m n L M N r s u x d e p : R}
    (h : l*a+m*c+n*b=1) (h' : L*A+M*C+N*B=1)
    (ha : g ∣ t*(A*a)) (hc : g ∣ t*(C*c))
    (hab : g ∣ t*(A*b)) (hba : g ∣ t*(B*a))
    (hcb : g ∣ t*(C*b)) (hbc : g ∣ t*(B*c))
    (fa : e*B^2+(s-r)*x*B*C-d*A*C=p*a)
    (fc : (1-s)*x*A*C+u*C^2-e*A*B=p*c)
    (fb : d*A^2+(r-1)*x*A*B-u*B*C=p*b) :
    g ∣ t*p := by
  have hAB : g ∣ t*(A*B) := combine3 ha hbc hab (l*B) (m*A) (n*B)
    (by linear_combination -A*B*h)
  have hAC : g ∣ t*(A*C) := combine3 ha hc hab (l*C) (m*A) (n*C)
    (by linear_combination -A*C*h)
  have hBC : g ∣ t*(B*C) := combine3 hba hc hcb (l*C) (m*B) (n*B)
    (by linear_combination -B*C*h)
  have fA : g ∣ t*(p*C*a) := combine2 hBC hAC (e*B+(s-r)*x*C) (-d*C)
    (by linear_combination -C*fa)
  have fB : g ∣ t*(p*B*b) := combine2 hAB hBC (d*A+(r-1)*x*B) (-u*B)
    (by linear_combination -B*fb)
  have fC : g ∣ t*(p*A*c) := combine2 hAC hAB ((1-s)*x*A+u*C) (-e*A)
    (by linear_combination -A*fc)
  have tA : g ∣ t*(p*A) := combine3 ha fC hab (l*p) m (n*p)
    (by linear_combination -p*A*h)
  have tB : g ∣ t*(p*B) := combine3 hba hbc fB (l*p) (m*p) n
    (by linear_combination -p*B*h)
  have tC : g ∣ t*(p*C) := combine3 fA hc hcb l (m*p) (n*p)
    (by linear_combination -p*C*h)
  exact combine3 tA tC tB L M N (by linear_combination -p*h')

end

theorem phase_dvd {v : Vec Eis} {g t : ℤ} (h : StepDiv v g t) (u : zeroLine v)
    (hp : Primitive v) {X : Row} {p : Eis} (hx : Link v X p) :
    (g:Eis) ∣ t*p := by
  obtain ⟨l,hl⟩ := hp
  obtain ⟨ha,hc,hab,hba,hcb,hbc⟩ := h.prod u
  have j : star l.r*v.r+star l.s*v.t+star l.t*v.s=1 := by
    have e := congrArg star hl
    simp only [dot,dual,star_add,star_mul,star_star,star_one] at e
    linear_combination e
  simp only [dot,dual] at hl
  refine combine_phase (r:=W) (s:=star W) (x:=(X.x:Eis)) (d:=X.d) (u:=star X.d)
    (e:=(X.e:Eis)) hl j ha hc hab hba hcb hbc ?_ ?_ ?_
  · have e := congrArg Vec.r hx
    simp only [cross,action,sc,dual] at e
    linear_combination e
  · have e := congrArg Vec.s hx
    simp only [cross,action,sc,dual] at e
    linear_combination e
  · have e := congrArg Vec.t hx
    simp only [cross,action,sc,dual] at e
    linear_combination e

theorem phase_sq {v : Vec Eis} {g t : ℤ} (h : StepDiv v g t) (u : zeroLine v)
    (hp : Primitive v) {X : Row} {p : Eis} (hx : Link v X p) :
    g^2 ∣ t^2*p.norm := by
  obtain ⟨r,hr⟩ := phase_dvd h u hp hx
  refine ⟨r.norm,?_⟩
  apply Int.cast_injective (α:=Eis)
  simp only [Int.cast_mul,Int.cast_pow,norm_eis]
  have e := congrArg star hr
  simp only [star_mul,star_intCast] at e
  linear_combination (t:Eis)*star p*hr+(g:Eis)*r*e

#print axioms combine_phase
#print axioms phase_dvd
#print axioms phase_sq

end ThreeCubesResearch.NX
