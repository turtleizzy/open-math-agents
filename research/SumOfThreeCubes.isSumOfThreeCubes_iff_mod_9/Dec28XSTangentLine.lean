import Dec28XSTangentTransfer

/-! Returning to an integral line after removing sparse parameters. -/
namespace ThreeCubesResearch.XS.Sparse

variable {ι : Type*} [Fintype ι] {s : ι → ℚ_[2]} {x y z t : ℚ_[2]}
    {a b c n U V W : ℤ} {f g h : ι → ℤ}

theorem parallel {X Y Z : ℚ_[2]}
    (nv : a≠0 ∨ b≠0 ∨ c≠0)
    (p : b*(z-Z)=c*(y-Y)) (q : c*(x-X)=a*(z-Z)) (r : a*(y-Y)=b*(x-X)) :
    ∃ t : ℚ_[2], x=X+a*t ∧ y=Y+b*t ∧ z=Z+c*t := by
  obtain ⟨t,e1,e2,e3⟩ := collinear (x:=x-X) (y:=y-Y) (z:=z-Z)
    (U:=0) (V:=0) (W:=0) nv (by simpa using p) (by simpa using q) (by simpa using r)
  simp only [Int.cast_zero,zero_add] at e1 e2 e3
  exact ⟨t,by linear_combination e1,by linear_combination e2,by linear_combination e3⟩

theorem shifted (ex : x=origin U f s+a*t) (ey : y=origin V g s+b*t)
    (pair : ∀ i, a*g i-b*f i=0) :
    a*(y-V)=b*(x-U) := by
  have e : (a:ℚ_[2])*(∑ i, (g i:ℚ_[2])*s i)=b*(∑ i, (f i:ℚ_[2])*s i) := by
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [←mul_assoc,←mul_assoc]
    exact congrArg (· * s i) (by exact_mod_cast sub_eq_zero.mp (pair i))
  rw [ex,ey,origin,origin]
  linear_combination e

theorem return_line (ind : AlgebraicIndependent ℚ s) (hn : n≠0)
    (ha : |a| ≤ 2) (hb : |b| ≤ 2) (hc : |c| ≤ 2) (nv : a≠0 ∨ b≠0 ∨ c≠0)
    (dx : DInt x) (dy : DInt y) (dz : DInt z)
    (ex : x=origin U f s+a*t) (ey : y=origin V g s+b*t) (ez : z=origin W h s+c*t)
    (ev : a*x^2+b*y^2+c*z^2=0) (eq : x^3+y^3+z^3=n) :
    Represented n := by
  rcases transfer ind ex ey ez ev eq with done|all
  · exact done
  have shifted_line : ∃ u : ℚ_[2], x=U+a*u ∧ y=V+b*u ∧ z=W+c*u := by
    by_cases indep : ∃ i, b*h i-c*g i≠0 ∨ c*f i-a*h i≠0 ∨ a*g i-b*f i≠0
    · obtain ⟨i,ne⟩ := indep
      obtain ⟨algx,algy,algz⟩ := algebraic_pair hn ne ev (all i) eq
      exact collinear nv
        (erase_difference (f:=g) (g:=h) ind algy algz (by rw [ey,ez]; ring))
        (erase_difference (f:=h) (g:=f) ind algz algx (by rw [ex,ez]; ring))
        (erase_difference (f:=f) (g:=g) ind algx algy (by rw [ex,ey]; ring))
    · push Not at indep
      exact collinear nv
        (shifted ey ez (fun i => (indep i).1))
        (shifted ez ex (fun i => (indep i).2.1))
        (shifted ex ey (fun i => (indep i).2.2))
  obtain ⟨u,xu,yu,zu⟩ := shifted_line
  exact line ha hb hc nv dx dy dz xu yu zu ev eq

#print axioms return_line
end ThreeCubesResearch.XS.Sparse
