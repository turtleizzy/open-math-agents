import Dec27DicksonPair

/-! The exact product and three fixed residues at unbounded totals. -/

namespace ThreeCubesResearch.Dickson
open GUCone.Approx
variable {n l m w r p s q t S x y z : ℤ}

structure Row (n m S x y z : ℤ) : Prop where
  prod : 3*x*y*z=S^3-n
  sum : x+y+z ≡ 2*S [ZMOD m]
  localSol : Local n S

theorem Row.solves (row : Row n m S x y z) (eq : x+y+z=2*S) :
    (S-x)^3+(S-y)^3+(S-z)^3=n := by
  linear_combination -row.prod -
    (x^2+y^2+z^2-x*y-y*z-z*x-S*(x+y+z)+S^2)*eq

theorem Row.short (row : Row n m S x y z) (h : |x+y+z-2*S| < |m|) :
    (S-x)^3+(S-y)^3+(S-z)^3=n := by
  apply row.solves
  by_contra ne
  exact h.not_ge (Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr ne))
    ((abs_dvd_abs _ _).mpr row.sum.symm.dvd))

structure Output (b : Base n l m w) (r p s q t S x y z : ℤ) : Prop where
  row : Row n m S x y z
  total : P n l*S=top n l t
  first : A n l w*(r*s)*x=A n l t*(p*q)*b.a
  second : B n l w*p*y=B n l t*r*b.b
  third : B n l (-w)*q*z=B n l (-t)*s*b.c

variable {b : Base n l m w}

theorem Base.match_total (b : Base n l m w) (e : t ≡ w [ZMOD guard n l m w]) :
    ∃ S : ℤ, P n l*S=top n l t ∧ Local n S ∧ S ≡ b.S [ZMOD m] := by
  have d : (1890*P n l)*m ∣ guard n l m w := by
    refine ⟨n*h n l*A n l w*(m*B n l w)*(m*B n l (-w)),?_⟩
    unfold guard
    ring
  have ew := e.of_dvd d
  obtain ⟨S,eq,loc⟩ := b.chart.good t ((ew.of_dvd (dvd_mul_right _ _)).trans b.residue)
  refine ⟨S,eq,loc,Int.ModEq.mul_left_cancel' b.chart.bounds.1.ne' ?_⟩
  rw [eq,b.total]
  exact step_top (ew.of_dvd ⟨1890,by ring⟩)

theorem Pair.realize (v : Pair b r p s q) (N : ℕ) :
    ∃ i : ℕ, N ≤ i ∧ ∃ S x y z : ℤ, Output b r p s q i S x y z := by
  obtain ⟨i,hi,e,da,db,dc⟩ := v.select N
  obtain ⟨S,eq,loc,es⟩ := b.match_total e
  obtain ⟨na,nb,nc⟩ := b.numerators
  obtain ⟨nz,co,_,ed⟩ := v.data
  have ga : m*A n l w ∣ guard n l m w :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have gb : m*B n l w ∣ guard n l m w := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have gc : m*B n l (-w) ∣ guard n l m w := dvd_mul_left _ _
  have ea : (i:ℤ) ≡ w [ZMOD A n l w*m] := e.of_dvd (by rw [mul_comm];exact ga)
  have eb : (i:ℤ) ≡ w [ZMOD B n l w*m] := e.of_dvd (by rw [mul_comm];exact gb)
  have ec : (i:ℤ) ≡ w [ZMOD B n l (-w)*m] := e.of_dvd (by rw [mul_comm];exact gc)
  obtain ⟨x,hx,ex⟩ := transfer na (coprime_factor co.of_mul_right_left ga)
    (step_A n l ea) da ed b.a
  obtain ⟨y,hy,ey⟩ := transfer nb (coprime_factor co.of_mul_right_right.of_mul_right_left gb)
    (step_B n l eb) db v.one.congr b.b
  obtain ⟨z,hz,ez⟩ := transfer nc (coprime_factor co.of_mul_right_right.of_mul_right_right gc)
    (step_B n l ec.neg) dc v.two.congr b.c
  have sum := (ex.add ey).add ez
  rw [b.seed.sum] at sum
  exact ⟨i,hi,S,x,y,z,⟨b.product nz eq hx hy hz,sum.trans (es.symm.mul_left 2),loc⟩,
    eq,hx,hy,hz⟩

#print axioms Row.short
#print axioms Pair.realize
end ThreeCubesResearch.Dickson
