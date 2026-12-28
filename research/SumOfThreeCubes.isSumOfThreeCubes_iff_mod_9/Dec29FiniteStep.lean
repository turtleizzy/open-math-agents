import Dec29FiniteDirections

/-! A pair of consecutive levels produces a small direction at the lower precision. -/
namespace ThreeCubesResearch.FiniteLift

variable {B n : ℤ} {j k : ℕ} {a b p v : Tri}

theorem get_step (h : Near (B^j) a b) : ∃ v, b = inc a (B^j) v := by
  obtain ⟨x,hx⟩ := h.x.dvd
  obtain ⟨y,hy⟩ := h.y.dvd
  obtain ⟨z,hz⟩ := h.z.dvd
  exact ⟨⟨x,y,z⟩,Tri.ext (by simp only [inc]; omega) (by simp only [inc]; omega)
    (by simp only [inc]; omega)⟩

theorem incr_size {a q : ℤ} (h : Small B j a) (k : Small B (j+1) (a+B^j*q)) :
    Small B 2 (3*q) := by
  have bb := h.ten
  have bp : 0 < B := by omega
  have bj : 0 < B^j := by positivity
  have g : |B^j*q| ≤ B^(j+1)+B^j := calc
    _ = |(a+B^j*q)-a| := by rw [add_sub_cancel_left]
    _ ≤ |a+B^j*q| +|a| := abs_sub _ _
    _ ≤ _ := add_le_add k.le h.le
  rw [abs_mul,abs_of_pos bj,pow_succ,←mul_one (B^j)] at g
  have q0 : |q|≤B+1 := by apply le_of_mul_le_mul_left _ bj; nlinarith only [g]
  refine ⟨bb,?_⟩
  rw [abs_mul,abs_of_pos (show (0:ℤ)<3 by decide)]
  nlinarith only [q0,bb]

theorem inc_box (h : Box B j a) (g : Box B (j+1) (inc a (B^j) v)) :
    Box B 2 (sc 3 v) :=
  ⟨incr_size h.x g.x,incr_size h.y g.y,incr_size h.z g.z⟩

theorem step_tangent {m M : ℤ} (ne : M ≠ 0) (h : m ∣ M)
    (x : m*M ∣ F a-n) (y : m*M ∣ F (inc a M v)-n) :
    m ∣ dot (sc 3 v) (grad a) := by
  obtain ⟨u,hu⟩ := x
  obtain ⟨w,hw⟩ := y
  obtain ⟨q,hq⟩ := h
  refine ⟨w-u-q*(3*dot a (grad v)+M*F v),?_⟩
  apply mul_left_cancel₀ ne
  simp only [F,inc] at hu hw
  simp only [dot,grad,F,sc]
  linear_combination hw-hu-M*(3*(a.x*v.x^2+a.y*v.y^2+a.z*v.z^2)+
    M*(v.x^3+v.y^3+v.z^3))*hq

theorem short_step (h : Box B j a) (g : Box B (j+1) (inc a (B^j) v))
    (d : k≤j) (x : B^(j+k) ∣ F a-n) (y : B^(j+1+k) ∣ F (inc a (B^j) v)-n)
    (np : Near (B^j) a p) : Short B (B^k) p (sc 3 v) := by
  have bp : 0 < B := by have := h.x.ten; omega
  refine ⟨inc_box h g,(((np.drop (pow_dvd_pow B d)).grad.dot (sc 3 v)).dvd_iff.mp ?_)⟩
  apply step_tangent (n:=n) (by positivity : B^j≠0) (pow_dvd_pow B d)
  · rwa [mul_comm,←pow_add]
  · rw [mul_comm,←pow_add]
    exact (pow_dvd_pow B (by omega : j+k≤j+1+k)).trans y

#print axioms short_step

end ThreeCubesResearch.FiniteLift
