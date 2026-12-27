import Dec27RayDecode

/-! A ternary quadratic equation with one bounded coordinate. -/
namespace ThreeCubesResearch.RayConic

def norm (a b : ℤ) := a^2-a*b+b^2

def Form (n s z d a b : ℤ) : Prop :=
  0 < d ∧ s^2*norm a b+z^3*d*(2*a-b)=n*s*d^2

variable {n s z d a b c w l x : ℤ}

theorem Form.circle (q : Form n s z d a b) :
    norm (d*z^3+s^2*a) (s^2*b)=d^2*(z^6+n*s^3) := by
  have he := q.2
  unfold norm at *
  linear_combination s^2*he

theorem Form.of_circle (hs : s ≠ 0) (hd : 0 < d)
    (he : norm (d*z^3+s^2*a) (s^2*b)=d^2*(z^6+n*s^3)) : Form n s z d a b := by
  refine ⟨hd,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hs)
  unfold norm at *
  linear_combination he

theorem Form.squared (q : Form n s z d a b) :
    Zero n s z (d^2) (d*(2*a-b)) (norm a b) (d*b) := by
  have hd := q.1
  exact ⟨by positivity,by linear_combination q.2,by unfold norm; ring⟩

theorem Form.primitive (q : Form n s z d a b) (h : d ∣ norm a b) :
    ∃ l : ℤ, Zero n s z d (2*a-b) l b := by
  obtain ⟨l,hl⟩ := h
  refine ⟨l,q.1,?_,?_⟩
  · apply mul_left_cancel₀ q.1.ne'
    linear_combination q.2-s^2*hl
  · unfold norm at hl
    linear_combination 4*hl

theorem Form.coprime (q : Form n s z d a b) (h : IsCoprime d s) :
    d ∣ norm a b := by
  apply (h.pow_right (n:=2)).dvd_of_dvd_mul_left
  exact ⟨n*s*d-z^3*(2*a-b),by linear_combination q.2⟩

theorem Form.row (q : Form n s z d a b) (h : Window n s z)
    (hn : n ≠ 0) (hv : s ∣ n-z^3) (hs : 3*n^2*d^2 ≤ s) :
    ∃ x : ℤ, x^3+(s-x)^3+z^3=n := q.squared.row h hn hv hs

theorem Form.short (q : Form n s z d a b) (h : Window n s z)
    (hc : Squarefree (3*c)) (hv : s ∣ c*(n-z^3))
    (hw : 0 < w) (hm : ∃ i j : ℤ, w=i*(c*z^3)+j*s^2)
    (hd : d ∣ norm a b) (hs : 3*w*d ≤ s) :
    ∃ x : ℤ, x^3+(s-x)^3+z^3=n ∧ a=d*x ∧ b=d*(2*x-s) := by
  obtain ⟨l,p⟩ := q.primitive hd
  obtain ⟨x,hx,hb,_⟩ := p.short h hc hv hw hm hs
  obtain ⟨i,j,hij⟩ := hm
  obtain ⟨k,hk⟩ := p.modulus hv
  have e : s^2 ∣ w*(2*a-b-s*d) := by
    exact ⟨i*k+j*(2*a-b-s*d),by linear_combination (2*a-b-s*d)*hij+i*hk⟩
  have he := p.capture h hw e hs
  exact ⟨x,hx,by linarith only [he,hb],hb⟩

theorem of_row (h : x^3+(s-x)^3+z^3=n) (hd : 0 < d) :
    Form n s z d (d*x) (d*(2*x-s)) := by
  rw [←h]
  exact ⟨hd,by unfold norm;ring⟩

#print axioms Form.circle
#print axioms Form.short
#print axioms Form.row
end ThreeCubesResearch.RayConic
