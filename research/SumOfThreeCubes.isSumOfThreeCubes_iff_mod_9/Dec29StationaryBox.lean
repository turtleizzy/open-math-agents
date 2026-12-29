import Dec29StationaryShape

/-! Bounds for the two linear combinations near the binary point. -/
namespace ThreeCubesResearch.Stationary

variable {D R T P L r t x X a b n : ℤ} {j : ℕ}

lemma transport₂ (hd : 0 < D) (hR : |D*r-R| ≤ D*(9*P^4))
    (hT : |D*t-T| ≤ D*(9*L*P^4)) (hc : 9*|a| +9*|b| *L ≤ 310000)
    (hX : D*X = a*R+b*T) (hx : x = a*r + b*t) :
    |x-X| ≤ 310000*P^4 := by
  apply le_of_mul_le_mul_left _ hd
  have hh : D*(x-X) = a*(D*r-R)+b*(D*t-T) := by
    rw [mul_sub,hX,hx]
    ring
  calc
    _ = |a*(D*r-R)+b*(D*t-T)| := by rw [←hh,abs_mul,abs_of_pos hd]
    _ ≤ |a*(D*r-R)| + |b*(D*t-T)| := abs_add_le _ _
    _ ≤ |a| *(D*(9*P^4))+|b| *(D*(9*L*P^4)) := by
      simp only [abs_mul]
      gcongr
    _ = D*((9*|a| +9*|b| *L)*P^4) := by ring
    _ ≤ D*(310000*P^4) := by gcongr

theorem box (hs : Seed n) (hj : 2 ≤ j) (X Y Z : ℤ) :
    ∃ x y z w : ℤ, n = x^3+y^3+z^3+3^(j*8+8)*w ∧ UnitOne w ∧
      |x-X| ≤ 310000*3^(j*4) ∧ |y-Y| ≤ 310000*3^(j*4) ∧ |z-Z| ≤ 310000*3^(j*4) := by
  obtain ⟨E,U,m,b,g,d,L,l,rfl,hn,hU,hu,hd,hg,hb,hL,hE,bp,bc,_,lc,bl⟩ := hs
  have hp : 0 < 1+b^3 := by positivity
  let P := (3:ℤ)^j
  let R := X+b^2*Y
  let T := b*X-Y
  obtain ⟨r,t,v,w,he,hw,hR,hT,hZ⟩ :=
    binary_lifts hu hd hn hg hb hL hE hj hp R T Z
  refine ⟨r+b^2*(P^2*t),b*r-P^2*t,9*P^2*v,w,?_,hw,?_,?_,?_⟩
  · rw [pow_add (3:ℤ) (j*8),pow_mul]
    change E*m = _ + _ + _ + (P^8*3^8)*w
    change E*m = E*U*(r^3 + 3*b*r*(P^2*t)^2 + (b^3-1)*(P^2*t)^3) +
        (9*P^2*v)^3 + 6561*P^8*w at he
    rw [←hU] at he
    linear_combination he
  · rw [pow_mul]
    refine transport₂ hp hR hT (a:=1) (b:=b^2) ?_ ?_ (by ring)
    · rw [abs_one,abs_of_nonneg (sq_nonneg b),mul_assoc]
      omega
    · unfold R T
      ring
  · rw [pow_mul]
    refine transport₂ hp hR hT (a:=b) (b:=-1) ?_ ?_ (by ring)
    · rw [abs_of_pos bp,abs_neg,abs_one]
      omega
    · unfold R T
      ring
  · rw [pow_mul]
    exact hZ.trans (by gcongr; decide)

#print axioms box

end ThreeCubesResearch.Stationary
