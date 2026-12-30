import Dec30QCLinePerm

/-! An integral one-variable lifting argument allowing a simple factor in the derivative. -/
namespace ThreeCubesResearch.QC

namespace Line

variable {A : Type*} [CommRing A]

def d1 (x y z a b c : A) := 3*(x^2*a+y^2*b+z^2*c)
def deriv (x y z a b c j : A) := d1 (x+j*a) (y+j*b) (z+j*c) a b c
def slope (M N R S x y z : A) := d1 x y z (dx M N R S) (dy M N S) (dz M N R S)

theorem taylor (x y z a b c j h : ℤ) :
    ∃ e f : ℤ, cub x y z a b c (j+h)=cub x y z a b c j+h*deriv x y z a b c j+h^2*e ∧
    deriv x y z a b c (j+h)=deriv x y z a b c j+h*f := by
  refine ⟨3*(x*a^2+y*b^2+z*c^2)+(3*j+h)*(a^3+b^3+c^3),
    6*(x*a^2+y*b^2+z*c^2)+(6*j+3*h)*(a^3+b^3+c^3),?_⟩
  unfold cub deriv d1
  constructor <;> ring

variable {x y z a b c j w d n : ℤ}

theorem digits {p : ℤ} (hd : deriv x y z a b c j=w*d)
    (hc : IsCoprime p d) (he : p*w^2 ∣ n-cub x y z a b c j) (k : ℕ) :
    ∃ t : ℤ, p^k ∣ n-cub x y z a b c t := by
  suffices g : ∀ i : ℕ, ∃ t v : ℤ, p^i*(p*w^2) ∣ n-cub x y z a b c t ∧
      deriv x y z a b c t=w*v ∧ IsCoprime p v by
    obtain ⟨t,_,ht,_,_⟩ := g k
    exact ⟨t,dvd_trans (dvd_mul_right _ _) ht⟩
  intro i
  induction i with
  | zero => exact ⟨j,d,by simpa using he,hd,hc⟩
  | succ i ih =>
    obtain ⟨t,v,⟨q,hq⟩,hv,cp⟩ := ih
    obtain ⟨r,s,hs⟩ := cp
    let h := p^i*p*w*s*q
    obtain ⟨e,f,h₁,h₂⟩ := taylor x y z a b c t h
    refine ⟨t+h,v+p^i*s*q*f*p,⟨r*q-p^i*(s*q)^2*e,?_⟩,?_,?_⟩
    · rw [pow_succ,h₁,hv]
      unfold h
      linear_combination hq-p^i*p*w^2*q*hs
    · rw [h₂,hv]
      unfold h
      ring
    · exact (show IsCoprime p v from ⟨r,s,hs⟩).add_mul_right_right _

variable {p : ℕ} [Fact p.Prime]

theorem simple (he : (p:ℤ) ∣ n-cub x y z a b c j)
    (hd : ¬ (p:ℤ) ∣ deriv x y z a b c j) (k : ℕ) :
    ∃ t : ℤ, (p:ℤ)^k ∣ n-cub x y z a b c t := by
  exact digits (w:=1) (d:=deriv x y z a b c j) (by ring)
    (cop_mod (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hd)) (by simpa using he) k

theorem ramified (he : (p:ℤ)^3 ∣ n-cub x y z a b c j)
    (hd : ¬ (p:ℤ)^2 ∣ deriv x y z a b c j) (k : ℕ) :
    ∃ t : ℤ, (p:ℤ)^k ∣ n-cub x y z a b c t := by
  by_cases h : (p:ℤ) ∣ deriv x y z a b c j
  · obtain ⟨d,hd'⟩ := h
    refine digits hd' (cop_mod ?_) (by simpa [pow_succ',pow_one] using he) k
    intro e
    obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e
    exact hd ⟨u,by rw [hd',hu]; ring⟩
  · exact simple (dvd_trans (dvd_pow_self _ (by decide)) he) h k

#print axioms digits
#print axioms simple
#print axioms ramified

end Line

end ThreeCubesResearch.QC
