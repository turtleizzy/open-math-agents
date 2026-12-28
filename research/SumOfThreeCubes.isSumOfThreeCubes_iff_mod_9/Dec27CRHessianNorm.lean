import Dec27CRHessianBase
import Dec26GridCubic

/-! A cubic norm criterion for the trace equation appearing in the
    inverse of a Hessian row. -/
namespace ThreeCubesResearch.CRHessian.Fiber

open NormGrid
variable {n : ℚ}
abbrev E := Vec ℚ

def NN (n x : ℚ) : Prop := ∃ P : E, N n P=x

private theorem adj_zero (hn : ∀ b : ℚ, b^3≠n)
    (P : E) (h : adj n P=⟨0,0,0⟩) : P=⟨0,0,0⟩ := by
  have h0 : P.r^2-n*P.s*P.t=0 := congrArg Vec.r h
  have h1 : n*P.t^2-P.r*P.s=0 := congrArg Vec.s h
  have h2 : P.s^2-P.r*P.t=0 := congrArg Vec.t h
  have ht : P.t=0 := by
    by_contra p
    apply hn (P.s/P.t)
    field_simp
    linear_combination P.s*h2-P.t*h1
  have hs : P.s=0 := by simpa [ht] using h2
  have hr : P.r=0 := by simpa [ht] using h0
  exact Vec.ext hr hs ht

theorem vanishing (hn : ∀ b : ℚ, b^3≠n) (P : E)
    (he : N n P=0) : P=⟨0,0,0⟩ := by
  have h := adj_twice n P
  rw [he,show sc (0:ℚ) P=⟨0,0,0⟩ by simp [sc]] at h
  exact adj_zero hn P (adj_zero hn _ h)

theorem norm_adj (P : E) : N n (adj n P)=(N n P)^2 := by
  simp only [N,adj]
  ring

theorem NN.quot {x y : ℚ} (hx : NN n x) (hy : NN n y) (hp : y≠0) :
    NN n (x/y) := by
  obtain ⟨P,hP⟩ := hx
  obtain ⟨Q,hQ⟩ := hy
  refine ⟨sc (1/y) (mul n P (adj n Q)),?_⟩
  rw [norm_sc,NormGrid.norm_mul,norm_adj,hP,hQ]
  field_simp

theorem NN.prod {x y : ℚ} (hx : NN n x) (hy : NN n y) :
    NN n (x*y) := by
  obtain ⟨P,hP⟩ := hx
  obtain ⟨Q,hQ⟩ := hy
  exact ⟨mul n P Q,by rw [NormGrid.norm_mul,hP,hQ]⟩

theorem NN.of_sq {x : ℚ} (hx : NN n (x^2)) (hp : x≠0) : NN n x := by
  have h : NN n (x^3) := ⟨⟨x,0,0⟩,by simp [N]⟩
  have e := h.quot hx (pow_ne_zero 2 hp)
  rwa [show x^3/x^2=x by field_simp] at e

def tr (P : E) := 3*P.r
def add (P : E) (x : ℚ) : E := ⟨P.r+x,P.s,P.t⟩

theorem translate (P : E) (x : ℚ) :
    N n (add P x) = N n P+tr (adj n P)*x+tr P*x^2+x^3 := by
  simp only [N,tr,add,adj]
  ring

theorem norm_ratio (D H : E) (l r : ℚ)
    (e : N n D=l*r) :
    r*N n (add (mul n D H) l)-l*N n (add (mul n D H) r)=
      l*r*(r-l)*(N n H-tr (mul n D H)-(l+r)) := by
  rw [translate,translate,NormGrid.norm_mul,e]
  ring

theorem trace_implies_norm (hn : ∀ b : ℚ, b^3≠n) (D H : E) (l r : ℚ)
    (e : N n D=l*r) (p : N n D≠0)
    (eq : N n H=tr (mul n D H)+(l+r)) : NN n l := by
  rw [e] at p
  have pl := left_ne_zero_of_mul p
  have pr := right_ne_zero_of_mul p
  apply NN.of_sq _ pl
  by_cases same : l=r
  · exact ⟨D,by rw [e,←same,sq]⟩
  have rel := norm_ratio D H l r e
  rw [eq] at rel
  have rel' : r*N n (add (mul n D H) l)=l*N n (add (mul n D H) r) := by
    linear_combination rel
  have p2 : N n (add (mul n D H) r)≠0 := by
    intro h
    rw [h,mul_zero] at rel'
    have h' := (mul_eq_zero.mp rel').resolve_left pr
    have a : (mul n D H).r+l=0 := congrArg Vec.r (vanishing hn _ h')
    have b : (mul n D H).r+r=0 := congrArg Vec.r (vanishing hn _ h)
    apply same
    linear_combination a-b
  have h1 : NN n (N n (add (mul n D H) l)) := ⟨_,rfl⟩
  have h2 : NN n (N n (add (mul n D H) r)) := ⟨_,rfl⟩
  have h3 : NN n (l*r) := ⟨D,e⟩
  have h4 := h3.prod (h1.quot h2 p2)
  rw [show l*r*(N n (add (mul n D H) l)/N n (add (mul n D H) r))=l^2 by
    field_simp
    linear_combination rel'] at h4
  exact h4

#print axioms vanishing
#print axioms norm_adj
#print axioms NN.quot
#print axioms NN.of_sq
#print axioms translate
#print axioms norm_ratio
#print axioms trace_implies_norm
end ThreeCubesResearch.CRHessian.Fiber
