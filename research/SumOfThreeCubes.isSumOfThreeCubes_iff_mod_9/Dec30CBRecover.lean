import Dec30CBRank

/-! Equivalence with the integral pencil for primitive output triples. -/

namespace ThreeCubesResearch.Bridge

open NX.Toric

set_option maxHeartbeats 2100000

variable {n a b c d u v g x y z : ℤ}

variable {s k : ℤ}

theorem Chart.clear (w : Chart (n*a) (n*b) (n*d) s k u v x y z) :
    n*A a b u v=H u v*s*x ∧ n*B a b u v=H u v*s*y ∧ n*(d*H u v)=H u v*s*z := by
  unfold A B
  refine ⟨?_,?_,?_⟩
  · linear_combination -v^2*w.diff-H u v*w.left
  · linear_combination u^2*w.diff-H u v*w.right
  linear_combination -H u v*w.last

theorem Chart.integral (w : Chart (n*a) (n*b) (n*d) s k u v x y z)
    (pr : Primitive x y z) : n ∣ H u v*s := by
  obtain ⟨i,j,l,e⟩ := pr
  obtain ⟨A₁,B₁,D₁⟩ := w.clear
  refine ⟨i*A a b u v+j*B a b u v+l*(d*H u v),?_⟩
  linear_combination -i*A₁-j*B₁-l*D₁-H u v*s*e

theorem Chart.hit (p : Row n a b c d) (hn : n≠0) (w : Chart (n*a) (n*b) (n*d) s k u v x y z)
    (e : x^3+y^3+z^3=n) (eg : H u v*s=n*g) :
    Hit n a b d u v g ∧ A a b u v=g*x ∧ B a b u v=g*y ∧ d*H u v=g*z := by
  obtain ⟨r,t,l⟩ := w.clear
  rw [eg] at r t l
  have hx : A a b u v=g*x := mul_left_cancel₀ hn (by linear_combination r)
  have hy : B a b u v=g*y := mul_left_cancel₀ hn (by linear_combination t)
  have hz : d*H u v=g*z := mul_left_cancel₀ hn (by linear_combination l)
  refine ⟨⟨w.dir,?_,⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩,?_⟩,hx,hy,hz⟩
  · intro h
    rw [h,mul_zero] at eg
    exact mul_ne_zero (hpos w.dir).ne' w.nz eg
  rw [← level p,hx,hy,hz]
  linear_combination g^3*e

theorem rank_iff (p : Row n a b c d) (hn : n≠0) (e : x^3+y^3+z^3=n)
    (pr : Primitive x y z) :
    (∃ s, Rank (n*a) (n*b) (n*d) s x y z) ↔
    ∃ u v g, Hit n a b d u v g ∧ A a b u v=g*x ∧ B a b u v=g*y ∧ d*H u v=g*z := by
  constructor
  · rintro ⟨s,h⟩
    obtain ⟨u,v,k,w⟩ := h.chart
    obtain ⟨g,eg⟩ := w.integral pr
    exact ⟨u,v,g,w.hit p hn e eg⟩
  rintro ⟨u,v,g,w,hx,hy,hz⟩
  obtain ⟨i,j,l,s,k,_,es,q⟩ := w.chart p hn
  obtain ⟨r,t,f⟩ := q.clear
  have ix : i=x := by
    apply mul_left_cancel₀ (mul_ne_zero hn w.nz)
    rw [hx,es.symm] at r
    linear_combination -r
  have jy : j=y := by
    apply mul_left_cancel₀ (mul_ne_zero hn w.nz)
    rw [hy,es.symm] at t
    linear_combination -t
  have lz : l=z := by
    apply mul_left_cancel₀ (mul_ne_zero hn w.nz)
    rw [hz,es.symm] at f
    linear_combination -f
  rw [ix,jy,lz] at q
  exact ⟨s,q.rank⟩

#print axioms Chart.hit
#print axioms rank_iff

end ThreeCubesResearch.Bridge
