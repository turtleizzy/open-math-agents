import Dec27RayGap

/-! Recover both integral summands and the entire zero from the trace. -/
namespace ThreeCubesResearch.RayConic

variable {n s z d t l r c w x : ℤ}

theorem Zero.decode (q : Zero n s z d t l r) (hs : s ≠ 0)
    (hc : Squarefree (3*c)) (hv : s ∣ c*(n-z^3)) (ht : t=s*d) :
    ∃ x : ℤ, x^3+(s-x)^3+z^3=n ∧ r=d*(2*x-s) ∧ l=d*(x^2-x*(s-x)+(s-x)^2) := by
  have hd := q.pos.ne'
  have hk : s*l=d*(n-z^3) := by
    apply mul_left_cancel₀ hs
    linear_combination q.plane - z^3*ht
  have hr : 3*s*r^2=d^2*(4*(n-z^3)-s^3) := by
    linear_combination s*q.cone + 4*d*hk - s*(t+s*d)*ht
  obtain ⟨x,hx⟩ := NormGrid.Hermitian.relax hd hs hc hv
    (show 3*(s^2*r)^2=d^2*s^3*(4*(n-z^3)-s^3) by linear_combination s^3*hr)
  have he : r=d*(2*x-s) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hs)
    linear_combination hx
  have hl : l=d*(x^2-x*(s-x)+(s-x)^2) := by
    apply mul_left_cancel₀ hd
    apply mul_left_cancel₀ (show (4:ℤ) ≠ 0 by decide)
    linear_combination -q.cone+(t+s*d)*ht+3*(r+d*(2*x-s))*he
  refine ⟨x,?_,he,hl⟩
  apply mul_left_cancel₀ hd
  linear_combination hk-s*hl

theorem Zero.short (q : Zero n s z d t l r) (h : Window n s z)
    (hc : Squarefree (3*c)) (hv : s ∣ c*(n-z^3))
    (hw : 0 < w) (hm : ∃ i j : ℤ, w=i*(c*z^3)+j*s^2) (hs : 3*w*d ≤ s) :
    ∃ x : ℤ, x^3+(s-x)^3+z^3=n ∧ r=d*(2*x-s) ∧ l=d*(x^2-x*(s-x)+(s-x)^2) := by
  obtain ⟨i,j,hij⟩ := hm
  obtain ⟨k,hk⟩ := q.modulus hv
  have e : s^2 ∣ w*(t-s*d) := by
    exact ⟨i*k+j*(t-s*d),by linear_combination (t-s*d)*hij+i*hk⟩
  exact q.decode h.pos.ne' hc hv (q.capture h hw e hs)

theorem Zero.row (q : Zero n s z d t l r) (h : Window n s z)
    (hn : n ≠ 0) (hv : s ∣ n-z^3) (hs : 3*n^2*d ≤ s) :
    ∃ x : ℤ, x^3+(s-x)^3+z^3=n := by
  have hc : Squarefree (3*(1:ℤ)) := by simpa using Int.prime_three.squarefree
  have hv' : s ∣ 1*(n-z^3) := by simpa
  have hm : s^2 ∣ n^2*(t-s*d) := by simpa using q.automatic hv'
  obtain ⟨x,hx,_⟩ := q.decode h.pos.ne' hc hv'
    (q.capture h (sq_pos_of_ne_zero hn) hm hs)
  exact ⟨x,hx⟩

theorem encode (hx : x^3+(s-x)^3+z^3=n) (hd : 0 < d) :
    Zero n s z d (s*d) (d*(x^2-x*(s-x)+(s-x)^2)) (d*(2*x-s)) := by
  rw [←hx]
  exact ⟨hd,by ring,by ring⟩

#print axioms Zero.short
#print axioms Zero.row
#print axioms encode
end ThreeCubesResearch.RayConic
