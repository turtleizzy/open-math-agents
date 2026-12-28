import Dec28MarkedParameters

/-! Transport the integral norm and the output along one congruence class. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer

variable {n k C D t Y d β : ℤ} {P M : ℕ} {U : Vec ℤ} {T : Eis}
variable {u l F G' y m : ℤ} {Q : ℕ} {V : Vec ℤ}

theorem Same.pair (h : Same m C D F G' U V) (e : t ≡ u [ZMOD m]) (n : ℤ) :
    Rel m (single n C D t U) (single n F G' u V) := by
  have j {a b c d : ℤ} (p : a ≡ b [ZMOD m]) (q : c ≡ d [ZMOD m]) :
      Rel m (J a c) (J b d) := ⟨p.add q,q.mul_left _⟩
  have z := Int.ModEq.refl (n:=m) 0
  have a := j ((h.c.mul_left 3).mul ((h.aval n).mul e))
    ((h.re.mul h.c).add (((h.lin.mul z).add (h.quad.mul h.d)).mul_left n))
  have b := j z (((h.re.mul h.d).add (h.lin.mul h.c)).add ((h.quad.mul_left n).mul z))
  have c := j z (((h.re.mul z).add (h.lin.mul h.d)).add (h.quad.mul h.c))
  have i := Rel.cast h.c
  have k := Rel.cast h.d
  have v : Rel m 0 0 := Rel.refl 0
  have x := Rel.cast e
  apply norm_rel
  · exact add_rel (Rel.refl _) (x.mul (add_rel (i.mul a)
      ((Rel.refl (n:Eis)).mul (add_rel (k.mul c) (v.mul b)))))
  · exact x.mul (add_rel (add_rel (i.mul b) (k.mul a)) (((Rel.refl (n:Eis)).mul v).mul c))
  exact x.mul (add_rel (add_rel (i.mul c) (k.mul b)) (v.mul a))

theorem Same.apply_y (h : Same (4*m) C D F G' U V) (e : t ≡ u [ZMOD 4*m])
    (s : Seed n P k C D U) (dc : IsCoprime (k^3-n) m)
    (a : D*Y=baseTop n C D t) (b : G'*y=baseTop n F G' u) :
    Y ≡ y [ZMOD m] := by
  have j := h.top e n
  rw [←a,←b] at j
  have p := (j.trans (h.d.symm.mul_right y)).mul_left (scaleTwo n^2)
  rw [←mul_assoc,←mul_assoc,s.chart.d,mul_assoc,mul_assoc] at p
  exact cancel_mod dc.symm (Int.ModEq.mul_left_cancel' (by decide : (4:ℤ)≠0) p)

#print axioms Same.pair
#print axioms Same.apply_y

end ThreeCubesResearch.CubicBalance
