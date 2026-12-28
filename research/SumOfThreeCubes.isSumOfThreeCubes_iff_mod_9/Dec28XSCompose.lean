import Dec28XSTangentLine

/-!
A tangent sequence with bounded digits may be accompanied by finitely
many algebraically independent scalar parameters in arbitrary integral
directions.
-/
namespace ThreeCubesResearch.XS.Sparse

variable {ι : Type*} [Fintype ι] {s : ι → ℚ_[2]} {U V W n : ℤ}
    {f g h : ι → ℤ} (x y z d e l : Digits)

theorem compose (ind : AlgebraicIndependent ℚ s)
    (d0 : d.val 0=0) (e0 : e.val 0=0) (l0 : l.val 0=0)
    (mixx : x.point=origin U f s+d.point) (mixy : y.point=origin V g s+e.point)
    (mixz : z.point=origin W h s+l.point)
    (tg : ∀ j, (d.step j:ℤ_[2])*x.lim^2+e.step j*y.lim^2+l.step j*z.lim^2=0)
    (eq : x.point^3+y.point^3+z.point^3=n) : Represented n := by
  by_cases hn : n=0
  · exact ⟨0,0,0,by simp [hn]⟩
  have dx : DInt x.point := ⟨x.lim,rfl⟩
  have dy : DInt y.point := ⟨y.lim,rfl⟩
  have dz : DInt z.point := ⟨z.lim,rfl⟩
  have ht (j : ℕ) : d.step j*x.point^2+e.step j*y.point^2+l.step j*z.point^2=0 := by
    have a := congrArg (fun v : ℤ_[2] => (v:ℚ_[2])) (tg j)
    dsimp [Digits.point]
    push_cast at a
    exact a
  by_cases active : ∃ i : ℕ, d.step i≠0 ∨ e.step i≠0 ∨ l.step i≠0
  · obtain ⟨i,nv⟩ := active
    by_cases pair : ∃ j, e.step i*l.step j-l.step i*e.step j ≠ 0 ∨
        l.step i*d.step j-d.step i*l.step j ≠ 0 ∨
        d.step i*e.step j-e.step i*d.step j ≠ 0
    · obtain ⟨j,ne⟩ := pair
      obtain ⟨ax,ay,az⟩ := algebraic_pair hn ne (ht i) (ht j) eq
      have orth : x.point^2*d.point+y.point^2*e.point+z.point^2*l.point=0 := by
        have he := affine d e l (x.lim^2) (y.lim^2) (z.lim^2) 0
          (fun k _ => by linear_combination tg k)
        rw [d0,e0,l0] at he
        have a := congrArg (fun v : ℤ_[2] => (v:ℚ_[2])) he
        simpa [Digits.point] using a
      have base : x.point^2*origin U f s+y.point^2*origin V g s+z.point^2*origin W h s=n := by
        linear_combination eq-orth-x.point^2*mixx-y.point^2*mixy-z.point^2*mixz
      have val := erase_origin ind (ax.pow 2) (ay.pow 2) (az.pow 2) (isAlgebraic_intCast n) base
      exact plane (U:=U) (V:=V) (W:=W) hn (d.short i) (e.short i) (l.short i)
        (d.short j) (e.short j) (l.short j) ne dx dy dz (ht i) (ht j)
        (by linear_combination val) eq
    · push Not at pair
      obtain ⟨t,ex,ey,ez⟩ := on_line d e l 0 nv (fun k _ => pair k)
      simp only [d0,e0,l0,Int.cast_zero,zero_add] at ex ey ez
      rw [ex] at mixx
      rw [ey] at mixy
      rw [ez] at mixz
      exact return_line ind hn (d.short i) (e.short i) (l.short i) nv dx dy dz
        mixx mixy mixz (ht i) eq
  · push Not at active
    have hx := form d e l 1 0 0 0 (fun j _ => by simp [(active j).1])
    have hy := form d e l 0 1 0 0 (fun j _ => by simp [(active j).2.1])
    have hz := form d e l 0 0 1 0 (fun j _ => by simp [(active j).2.2])
    simp only [d0,e0,l0,Int.cast_one,Int.cast_zero,mul_zero,zero_mul,one_mul,add_zero,
      zero_add] at hx hy hz
    rw [mixx,mixy,mixz,hx,hy,hz,add_zero,add_zero,add_zero] at eq
    exact zero_origin ind eq

#print axioms compose
end ThreeCubesResearch.XS.Sparse
