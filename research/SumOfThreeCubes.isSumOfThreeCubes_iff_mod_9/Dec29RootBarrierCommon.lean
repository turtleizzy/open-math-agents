import Dec29RootBarrierRotate

/-! Under a strict height bound every denominator prime divides all three numerator coordinates. It can be cancelled without losing the progression. -/
namespace ThreeCubesResearch.RootBarrier

open Stride FX.Mesh Seven

def Slow (a b : ℕ) (T : ℕ → Vec) :=
  ∃ (C : ℤ) (N : ℕ), ∀ q : ℕ, N < q → sz (T q)^b≤ C*(q:ℤ)^(a+b)

variable {n D : ℤ} {A : Vec} {E p a b : ℕ} {T : ℕ → Vec}

theorem Fixed.common_prime (f : Fixed n D A E T) (d : D≠0) (hn : ∀ y : ℤ, y^3≠n)
    (s : Slow a b T) (rate : 2*a*(a+b)< b^2)
    (hp : p.Prime) (hd : (p:ℤ)∣D) (i : Fin 3) : (p:ℤ)∣A i := by
  by_contra w
  obtain ⟨C,N,h⟩ := s
  have t := f.turn i p hp.pos
  have bad : Bad D (RootBarrier.turn i A) (E*p) p :=
    ⟨hp,dvd_mul_left _ _,hd,by simpa [RootBarrier.turn] using w,no_zero t hn d⟩
  obtain ⟨q,e,y⟩ := bad.obstruction t rate C N
  exact y.not_ge ((pow_le_pow_left₀ (sz_nonneg _) (turn_le _ _) b).trans (h q e))

theorem Fixed.divide (f : Fixed n D A E T)
    {U : Vec} {d : ℤ} (hp : 0< p)
    (hd : D=(p:ℤ)*d) (hu : ∀ i, A i=(p:ℤ)*U i) :
    Fixed n d U (E*p) T := by
  refine ⟨f.row,?_,Nat.mul_pos f.pos hp,fun r i => ?_⟩
  · apply mul_left_cancel₀ (by positivity : (p:ℤ)^3≠0)
    have e := f.level
    simp only [cube,hd,hu] at e ⊢
    linear_combination e
  · rw [mul_assoc]
    let q := 1+E*(p*r)
    have u : IsCoprime (q:ℤ) (p:ℤ) := by
      refine ⟨1,-(E:ℤ)*r,?_⟩
      unfold q;push_cast;ring
    apply u.dvd_of_dvd_mul_left
    rw [show (p:ℤ)*(d*T q i-U i)=D*T q i-A i by rw [hd,hu];ring]
    exact f.close (p*r) i

#print axioms Fixed.common_prime
#print axioms Fixed.divide

end ThreeCubesResearch.RootBarrier
