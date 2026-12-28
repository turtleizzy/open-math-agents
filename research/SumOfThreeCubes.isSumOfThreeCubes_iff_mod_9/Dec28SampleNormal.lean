import Dec28SampleKernel

/-! Transfer the normalized interpolation test across fixed rational changes of scale. -/
namespace ThreeCubesResearch.SampleHeight

open Matrix CubicBalance.SkewAlgebra

structure Normal (f : ℤ → T) (x d a b : ℚ) : Prop where
  nd : d≠0
  na : a≠0
  nb : b≠0
  first : ∀ t : ℤ, (f t 0:ℚ)=a*evalG x ((d*t)^2)
  second : ∀ t : ℤ, (f t 1:ℚ)=b*(evalE x ((d*t)^2)+(d*t)*evalI x ((d*t)^2))
  third : ∀ t : ℤ, (f t 2:ℚ)=b*(2*((d*t)*evalI x ((d*t)^2)))

def adjust (a b w : ℚ) (v : T) : Q :=
  ![a*v 0/w,b*v 1/w,b*((v 1:ℚ)+2*v 2)/w]

variable {f : ℤ → T} {x d a b w : ℚ} {v : T}

theorem adjust_zero (ha : a≠0) (hb : b≠0) (hw : w≠0)
    (eq : adjust a b w v=0) : v=0 := by
  have e0 := congrFun eq 0
  have e1 := congrFun eq 1
  have e2 := congrFun eq 2
  simp [adjust,div_eq_zero_iff,ha,hb,hw] at e0 e1
  simp [adjust,div_eq_zero_iff,hb,hw,e1] at e2
  funext j
  fin_cases j <;> assumption

theorem Normal.dot (e : Normal f x d a b) (t : ℤ) (v : T) (hw : w≠0) :
    ((f t ⬝ᵥ v : ℤ):ℚ)=w*pairing x (d*t) (adjust a b w v) := by
  simp only [dotProduct,Fin.sum_univ_three]
  push_cast
  rw [e.first,e.second,e.third]
  simp [pairing,adjust]
  field_simp
  ring

#print axioms adjust_zero
#print axioms Normal.dot

end ThreeCubesResearch.SampleHeight
