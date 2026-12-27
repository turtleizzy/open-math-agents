import Dec27ReciprocalMatch

/-! A finite divisor test for each integral element of a pure cubic order. -/
namespace ThreeCubesResearch.ReciprocalPlane
namespace Compression

def J (x y : ℤ) := x^2+x*y+y^2
def K (h p f : ℤ) := p*J f (f+p*h)
def left (t u p f : ℤ) := f+p*t*u
def mid (h s v p f : ℤ) := f^2+p*s*v*(2*f+p*h)
def right (r s u p f : ℤ) := -(f*r+p*s^2*u)

set_option maxHeartbeats 2200000 in
theorem identity (d r s t p f : ℤ) :
    let u := U d r 1 t s
    let v := V r 1 t s
    let h := H t s d
    let k := K h p f
    let w := s^3*k-f^3
    d*(w*left t u p f ^ 3+mid h s v p f ^ 3) =
      k*(w*norm d r s t-right r s u p f ^ 3) := by
  dsimp only
  unfold K J left mid right norm H U V
  ring

variable {d r s t u v h p q f w n : ℤ}

def test (d r s t p q f w : ℤ) : Prop :=
  q≠0 ∧ w≠0 ∧ K (H t s d) p f=d*q^3 ∧ w^3+f^3=d*(s*q)^3 ∧
    q∣left t (U d r 1 t s) p f ∧ w∣right r s (U d r 1 t s) p f

theorem test.solve (hd : d≠0) (h : test d r s t p q f w) :
    ∃ X Y Z : ℤ, left t (U d r 1 t s) p f=q*X ∧ mid (H t s d) s (V r 1 t s) p f=w*q*Y ∧
      right r s (U d r 1 t s) p f=w*Z ∧ norm d r s t=X^3+Y^3+Z^3 := by
  obtain ⟨hq,hw,hk,hh,⟨X,hX⟩,⟨Z,hZ⟩⟩ := h
  have eq := identity d r s t p f
  dsimp only at eq
  rw [hk,hX,hZ,show s^3*(d*q^3)-f^3=w^3 by linear_combination -hh] at eq
  have he : mid (H t s d) s (V r 1 t s) p f ^ 3=(w*q)^3*(norm d r s t-X^3-Z^3) := by
    apply mul_left_cancel₀ hd
    linear_combination eq
  obtain ⟨Y,hY⟩ := (Int.pow_dvd_pow_iff (by decide : 3≠0)).mp
    (show (w*q)^3 ∣ mid (H t s d) s (V r 1 t s) p f ^ 3 from ⟨_,he⟩)
  refine ⟨X,Y,Z,hX,hY,hZ,?_⟩
  rw [hY] at he
  apply mul_left_cancel₀ (pow_ne_zero 3 (mul_ne_zero hw hq))
  linear_combination -he

theorem test.sufficient (hd : d≠0) (hn : norm d r s t=n) (h : test d r s t p q f w) :
    SumOfThreeCubes.IsSumOfThreeCubes n := by
  obtain ⟨X,Y,Z,_,_,_,he⟩ := h.solve hd
  exact ⟨X,Y,Z,hn.symm.trans he⟩

#print axioms identity
#print axioms test.sufficient
end Compression
end ThreeCubesResearch.ReciprocalPlane
