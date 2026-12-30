import Dec30QCRatProduct

/-! An integral system for the full rational input, with no output cubic equation as a hypothesis. -/
namespace ThreeCubesResearch.QC

namespace Center

def J (n p b c d k v : ℤ) :=
  b^2*k^2*v-3*p*n*c*(p^2+2*b*c*k)-3*n^2*d^3*c^4

/-- The output is omitted. The input and return equations determine it. -/
structure Data (n p b c d k v w y u : ℤ) : Prop where
  bp : b ≠ 0
  cp : 0 < c
  dp : 0 < d
  bc : IsCoprime b c
  pd : IsCoprime p d
  pb : IsCoprime p b
  pc : IsCoprime p c
  input : p*v=b^3-n*c^3
  level : 2*p^2+3*b*c*k=d^3*v
  weight : J n p b c d k v*w=3*p*n*(b^3+n*c^3)
  third : b^2*u=n*c^2-(p^2+b*c*k)*w
  pair : 3*d*b^3*y=p*(3*p^2+4*b*c*k)*w-3*p*n*c^2+b*k*v

variable {n p b c d a k v w s y u : ℤ}

theorem determinant (n : ℤ) (ht : 2*p^2+3*b*c*k=d^3*v) :
    W (n*(d*c)^3) p (b*c*k)=d^3*c^2*J n p b c d k v := by
  unfold W J
  linear_combination (b*c*k)^2*ht

theorem Scale.data (hf : Free n) (hi : Scale n p b c d a s y u) :
    ∃ k v w : ℤ, a=b*c*k ∧ s=d^2*w ∧ Data n p b c d k v w y u := by
  obtain ⟨v,hv,ht⟩ := hi.split
  obtain ⟨w,hw,hu⟩ := hi.square
  obtain ⟨k,rfl⟩ := hi.factor hf hv ht
  have he : 2*p^2+3*b*c*k=d^3*v := by linear_combination ht
  refine ⟨k,v,w,rfl,hw,hi.bp,hi.cp,hi.dp,hi.bc,hi.pd,hi.common hf,(hi.primal hv).1,
    hv,he,?_,hu,?_⟩
  · have hd := hi.weight
    rw [hw,determinant n he] at hd
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 6 hi.dp.ne') (pow_ne_zero 3 hi.cp.ne'))
    linear_combination hd
  · apply mul_left_cancel₀ hi.cp.ne'
    linear_combination hi.pair ht hw

theorem Data.equations (hi : Data n p b c d k v w y u) :
    let r := d*c
    let q := d*b
    let a := b*c*k
    let s := d^2*w
    q^3=n*r^3+p*(2*p^2+3*a) ∧
    W (n*r^3) p a*(r*s)=3*p*(n*r^3)*(n*r^3+q^3) ∧
    q^2*u=n*r^2-(p^2+a)*s ∧
    3*q^3*(r*y)=p*(3*p^2+4*a)*(r*s)-3*p*(n*r^3)+a*(2*p^2+3*a) := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination -d^3*hi.input-p*hi.level
  · rw [determinant n hi.level]
    linear_combination d^6*c^3*hi.weight
  · linear_combination d^2*hi.third
  · linear_combination d^3*c*hi.pair-b*c*k*hi.level

#print axioms Scale.data
#print axioms Data.equations

end Center

end ThreeCubesResearch.QC
