import Dec29SevenAdjugate

/-! Combining the two gradient lines and detecting a nonzero projection. -/
namespace ThreeCubesResearch.Seven

open Stride QuadLift

variable {n D G m j k B g a b c : ℤ} {q : ℕ} {A X v : Vec}

theorem line_crt (hq : (q:ℤ)=g*B) (h : IsCoprime g B) (u : IsCoprime B a)
    (l : ∀ i, g∣v i-c*X i^2) (r : ∀ i, B∣a*v i-b*X i^2) : parallel q v X := by
  obtain ⟨s,t,hu⟩ := u
  obtain ⟨e,f,he⟩ := h
  refine ⟨f*B*c+e*g*t*b,?_⟩
  intro i
  rw [hq]
  obtain ⟨o,ho⟩ := l i
  obtain ⟨y,hy⟩ := r i
  refine ⟨f*o+e*(t*y+s*v i),?_⟩
  linear_combination f*B*ho+e*g*t*hy-e*g*v i*hu-v i*he

theorem dot_ne (r : ∀ i, B∣a*v i-b*X i^2)
    (p : ¬B∣b*(D*cube X-polar A X)) : dot v (D • X-A)≠0 := by
  intro e
  apply p
  have h := dot_dvd (D • X-A) (X:=fun i => a*v i-b*X i^2) r
  have d : dot (D • X-A) (fun i => a*v i-b*X i^2) =
      a*dot v (D • X-A)-b*(D*cube X-polar A X) := by simp [dot,polar,cube]; ring
  rwa [d,e,mul_zero,zero_sub,dvd_neg] at h

theorem gradient (h : cube A=n*D^3) (d : g∣G) (w : Same g (D • X) A)
    (hq : (q:ℤ)=g*B) (co : IsCoprime g B)
    (u : IsCoprime B (polar (axis n D A) X))
    (x : B∣polar (axis n D A) X*(G*j)-G*m*polar (QuadLift.base A) X)
    (y : B∣polar (axis n D A) X*k-G*m*X 2^2)
    (p : ¬B∣(A 0^2*A 2^3*G*m)*(D*cube X-polar A X)) :
    parallel q (adj n D A (G*m) (G*j) k) X ∧
    dot (adj n D A (G*m) (G*j) k) (D • X-A)≠0 := by
  have r := adj_right h x y
  exact ⟨line_crt hq co u (adj_left (m:=m) (j:=j) n D k d w) r,dot_ne r p⟩

#print axioms line_crt
#print axioms dot_ne
#print axioms gradient

end ThreeCubesResearch.Seven
