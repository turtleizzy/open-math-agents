import Dec27DicksonPatch

/-! Fixed initial terms for the two independent transfers. -/

namespace ThreeCubesResearch.Dickson
open Filter GUCone.Approx

def guard (n l m w : ℤ) : ℤ :=
  (n*h n l)*(1890 * P n l)*(m*A n l w)*(m*B n l w)*(m*B n l (-w))

structure Base (n l m w : ℤ) where
  first : ℤ
  chart : Chart n l first
  modulus : m ≠ 0
  three : 3 ∣ m
  residue : w ≡ first [ZMOD 1890 * P n l]
  S : ℤ
  total : P n l*S = top n l w
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  seed : Seed n S m a b c d e f

variable {n l m w t₀ : ℤ}

theorem Chart.base_at (c : Chart n l t₀) (nm : m≠0) (m3 : 3∣m) :
    ∃ w : ℤ, Nonempty (Base n l m w) := by
  obtain ⟨j,hj⟩ := eventually_atTop.mp (c.growth |n|)
  obtain ⟨i,hi,ei⟩ := high_mod (1890*P n l) (mul_ne_zero (by decide) c.bounds.1.ne') t₀ j
  obtain ⟨S,eq,loc⟩ := c.good i ei
  have large := hj i hi S eq
  have nz : S^3-n≠0 := by
    have aux : |S|≤|S|^3 := by
      simpa using pow_le_pow_right₀ (by have := abs_nonneg n;omega : 1≤|S|) (by decide : 1≤3)
    intro e
    rw [←abs_pow,sub_eq_zero.mp e] at aux
    exact large.not_ge aux
  obtain ⟨a,b,v,d,e,f,h⟩ := loc.seed nm nz
  exact ⟨i,⟨⟨t₀,c,nm,m3,ei,S,eq,a,b,v,d,e,f,h⟩⟩⟩

namespace Base
variable (b : Base n l m w)
include b

theorem numerators :
    A n l w ≠ 0 ∧ B n l w ≠ 0 ∧ B n l (-w) ≠ 0 := by
  have hm : A n l w * B n l w * B n l (-w) ≠ 0 := by
    rw [split b.total]
    exact mul_ne_zero (pow_ne_zero 3 (mul_ne_zero b.chart.ng b.chart.bounds.1.ne')) b.seed.non
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul hm),
    right_ne_zero_of_mul (left_ne_zero_of_mul hm),right_ne_zero_of_mul hm⟩

theorem guards : guard n l m w ≠ 0 := by
  obtain ⟨na,nb,nc⟩ := b.numerators
  have nn := b.chart.ng
  have np := b.chart.bounds.1
  have nh := b.chart.bounds.2.2
  have nm := b.modulus
  unfold guard
  positivity

theorem entries : b.a≠0 ∧ b.b≠0 ∧ b.c≠0 := by
  have hn : 3*b.a*b.b*b.c ≠ 0 := b.seed.prod.symm ▸ b.seed.non
  exact ⟨right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hn)),
    right_ne_zero_of_mul (left_ne_zero_of_mul hn),right_ne_zero_of_mul hn⟩

theorem units : IsCoprime m b.e ∧ IsCoprime m b.f := by
  have co := coprime_mod b.seed.unit ⟨0,1,by ring⟩
  exact ⟨co.of_mul_right_left.of_mul_right_right,co.of_mul_right_right⟩

theorem product {p q r s x y z t S : ℤ}
    (non : r*s*(p*q) ≠ 0) (hs : P n l*S=top n l t)
    (hx : A n l w*(r*s)*x=A n l t*(p*q)*b.a)
    (hy : B n l w*p*y=B n l t*r*b.b)
    (hz : B n l (-w)*q*z=B n l (-t)*s*b.c) :
    3*x*y*z=S^3-n := by
  have nj := pow_ne_zero 3 (mul_ne_zero b.chart.ng b.chart.bounds.1.ne')
  have hn := mul_ne_zero non (mul_ne_zero nj b.seed.non)
  apply mul_left_cancel₀ hn
  calc
    _ = 3*(A n l w*(r*s)*x)*(B n l w*p*y)*(B n l (-w)*q*z) := by
      rw [←split b.total]; ring
    _ = (r*s*(p*q))*(A n l t*B n l t*B n l (-t))*(3*b.a*b.b*b.c) := by
      rw [hx,hy,hz]; ring
    _ = _ := by rw [split hs,b.seed.prod];ring

end Base
#print axioms Base.product
end ThreeCubesResearch.Dickson
