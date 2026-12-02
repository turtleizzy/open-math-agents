import SplitLatticeQuadratic

/-! On a line through a tangent center and another point with coprime reduced
denominators, Bézout gives an integral anchor. The square denominator
obstruction then applies to the primitive direction. -/

namespace ThreeCubesResearch.SplitLatticeCenters

open IntegralSecant SplitLatticeQuadratic

/-- The leading coefficient of a lattice line contains the reduced denominator
of each rational intersection parameter. -/
theorem leading {U V : Vector} {p r n : ℤ} (cop : IsCoprime p r)
    (point : total (onLine U V r p)=n*p^3) : p∣total V := by
  apply (show IsCoprime p (r^3) from cop.pow_right).dvd_of_dvd_mul_right
  refine ⟨(n-total U)*p^2-3*polar V U*r^2-3*polar U V*r*p,?_⟩
  dsimp [total,polar,onLine] at point ⊢
  linear_combination point

/-- P/p and C/d determine a lattice line when p,d are coprime. If its
primitive direction W is tangent at C/d, the stronger factor p d² divides
the cubic sum of W. The two gcd assumptions on its content follow from
the reduced coordinates of the respective points. -/
theorem coprime_center {n p d g : ℤ} {P C W : Vector} (pn : p≠0) (gn : g≠0)
    (bez : IsCoprime p d) (gp : IsCoprime p g) (gd : IsCoprime d g)
    (sP : total P=n*p^3) (sC : total C=n*d^3) (tangent : polar C W=0)
    (line : ∀ i, d*P i-p*C i=g*W i) : p*d^2∣total W := by
  obtain ⟨h,k,e⟩ := bez
  let U : Vector := fun i => h*P i+k*C i
  have ppar : IsCoprime p (k*g) := IsCoprime.mul_right (show IsCoprime p k from
    ⟨h,d,by linear_combination e⟩) gp
  have dpar : IsCoprime d (-h*g) := IsCoprime.mul_right (show IsCoprime d (-h) from
    ⟨k,-p,by linear_combination e⟩) gd
  have aP : onLine U W (k*g) p=P := by
    funext i
    dsimp [onLine,U]
    linear_combination P i*e-k*line i
  have aC : onLine U W (-h*g) d=C := by
    funext i
    dsimp [onLine,U]
    linear_combination C i*e+h*line i
  have rP : total (onLine U W (k*g) p)=n*p^3 := aP ▸ sP
  obtain ⟨L,ld⟩ := leading ppar rP
  have dis : p*(-h*g)-(k*g)*d≠0 := by
    rw [show p*(-h*g)-(k*g)*d= -g by linear_combination -g*e]
    exact neg_ne_zero.mpr gn
  exact center_square_divisor pn ppar dpar dis ld rP (aC ▸ sC) (aC ▸ tangent)

/-- In particular, no hypothesis on direction content is needed if one
numerator from each endpoint is coprime to its denominator. -/
theorem reduced_center {n p d g : ℤ} {P C W : Vector} (pn : p≠0) (gn : g≠0)
    (bez : IsCoprime p d) (i j : Fin 3) (pi : IsCoprime p (P i)) (dj : IsCoprime d (C j))
    (sP : total P=n*p^3) (sC : total C=n*d^3) (tangent : polar C W=0)
    (line : ∀ k, d*P k-p*C k=g*W k) : p*d^2∣total W := by
  have gp : IsCoprime p g := by
    obtain ⟨u,v,h⟩ := bez.mul_right pi
    exact ⟨u+v*C i,v*W i,by linear_combination h-v*line i⟩
  have gd : IsCoprime d g := by
    obtain ⟨u,v,h⟩ := bez.symm.mul_right dj
    exact ⟨u+v*P j,-v*W j,by linear_combination h+v*line j⟩
  exact coprime_center pn gn bez gp gd sP sC tangent line

theorem no_monic_mod_nine {p : ℤ} (bad : p≡4 [ZMOD 9] ∨ p≡5 [ZMOD 9]) (V : Vector) :
    total V≠p := by
  intro h
  exact SumOfThreeCubes.mod_9_of_isSumOfThreeCubes p ⟨V 0,V 1,V 2,h.symm⟩ bad

end ThreeCubesResearch.SplitLatticeCenters
