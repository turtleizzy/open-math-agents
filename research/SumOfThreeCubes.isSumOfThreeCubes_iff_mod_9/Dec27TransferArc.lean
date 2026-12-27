import Dec27TransferCompare

/-! Distinct sums in three adjacent lifts of the same unit class. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

variable {p G H T a c x y i j : ℤ}

structure Arc (p G H T i a x : ℤ) : Prop where
  nonneg : 0≤x
  norm : a^2+3*x^2=4*H
  sum : a ≡ 1+i*G [ZMOD p*G]
  bound : T^2*a^2≤H

theorem Arc.first (w : Arc p G H T i a x) : a ≡ 1 [ZMOD G] := by
  apply (w.sum.of_dvd (dvd_mul_left G p)).trans
  exact Int.modEq_iff_dvd.mpr ⟨-i,by ring⟩

theorem Arc.distinct (hp : 3<p) (pg : p∣G) (ij : i < j) (ji : j-i≤2)
    (ga : 0<G) (w : Arc p G H T i a x) (u : Arc p G H T j c y) :
    a^2≠c^2 := by
  intro h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with he|he
  · obtain ⟨v,hv⟩ := u.sum.dvd
    obtain ⟨r,hr⟩ := w.sum.symm.dvd
    have eq : j-i=p*(v+r) := by
      apply mul_right_cancel₀ ga.ne'
      linear_combination hv+hr-he
    have low := Int.le_of_dvd (sub_pos.mpr ij) (show p∣j-i from ⟨v+r,eq⟩)
    omega
  have dv := dvd_add w.first.dvd u.first.dvd
  rw [he,show 1- -c+(1-c)=(2:ℤ) by ring] at dv
  have := Int.le_of_dvd (by decide : (0:ℤ)<2) (pg.trans dv)
  omega

theorem Arc.unit (pr : Prime p) (pg : p∣G) (dh : p∣H) (w : Arc p G H T i a x) :
    ¬ p∣x := by
  intro h
  apply pr.not_dvd_one
  apply (w.first.of_dvd pg).dvd_iff.mp
  apply pr.dvd_of_dvd_pow (n:=2)
  rw [show a^2=4*H-3*x^2 by linarith [w.norm]]
  exact dvd_sub (dvd_mul_of_dvd_right dh _) (dvd_mul_of_dvd_right (dvd_pow h (by decide)) _)

theorem Arc.compare (ct : IsCoprime G 3)
    (w : Arc p G H T i a x) (u : Arc p G H T j c y) : x^2 ≡ y^2 [ZMOD G] := by
  apply cancel_mod ct
  rw [show 3*x^2=4*H-a^2 by linarith [w.norm],show 3*y^2=4*H-c^2 by linarith [u.norm]]
  exact ((w.first.trans u.first.symm).pow 2).sub_left _

#print axioms Arc.distinct
#print axioms Arc.compare

end ThreeCubesResearch.ResidualTransfer
