import Dec28SpinSeed
import Dec28SpinScale

/-! Matching a determinant by a congruence on the three cube bases. -/
namespace ThreeCubesResearch.Spin
open Matrix Dec26GCMatrix NormGrid

open EisensteinResidual QuadraticAlgebra
open ResidualTransfer (Rel)

variable {m n n' d k : ℤ} {L h u v L' h' u' v' : Eis}

def denominator (x y z : ℤ) := (x+z)^2 * energy x y

structure Row (n m k x y z : ℤ) : Prop where
  level : source x y z ≡ n [ZMOD m]
  unit : IsCoprime m (denominator x y z)
  mark : x-y+z ≡ k*denominator x y z [ZMOD m]

variable {x y z x' y' z' : ℤ}

theorem Row.supply (s : Row n m k x y z) : Supplied n m k := by
  have hd : IsCoprime m (D x y z) :=
    s.unit.of_isCoprime_of_dvd_right ⟨x+z,by unfold denominator energy D; ring⟩
  have hc : IsCoprime m (first x y).norm := by
    rw [energy_first]
    exact s.unit.of_isCoprime_of_dvd_right (dvd_mul_left _ _)
  apply Spin.supply (seed x y z) s.level hd hc
  rw [area_first]
  refine (s.mark.mul_right _).trans ?_
  rw [show k * denominator x y z * energy x y = D x y z ^ 2 * k by
    unfold denominator energy D; ring]

theorem source_congr (a : x ≡ x' [ZMOD m]) (b : y ≡ y' [ZMOD m])
    (c : z ≡ z' [ZMOD m]) :
    source x y z ≡ source x' y' z' [ZMOD m] :=
  ((a.pow 3).add (b.pow 3)).add (c.pow 3)

theorem den_congr (a : x ≡ x' [ZMOD m]) (b : y ≡ y' [ZMOD m])
    (c : z ≡ z' [ZMOD m]) :
    denominator x y z ≡ denominator x' y' z' [ZMOD m] :=
  ((a.add c).pow 2).mul (((a.pow 2).sub (a.mul b)).add (b.pow 2))

theorem coprime_transfer {a b : ℤ} (he : a ≡ b [ZMOD m]) (hc : IsCoprime m b) :
    IsCoprime m a := by
  obtain ⟨i,j,e⟩ := hc
  obtain ⟨t,ht⟩ := he.dvd
  exact ⟨i+j*t,j,by linear_combination e - j*ht⟩

theorem Row.move (h : Row n m k x y z) (a : x' ≡ x [ZMOD m]) (b : y' ≡ y [ZMOD m])
    (c : z' ≡ z [ZMOD m]) : Row n m k x' y' z' := by
  have hd := den_congr a b c
  exact ⟨(source_congr a b c).trans h.level,coprime_transfer hd h.unit,
    ((a.sub b).add c).trans (h.mark.trans (hd.symm.mul_left k))⟩

theorem Row.change (h : Row n m k x y z) (he : d ≡ k [ZMOD m]) : Row n m d x y z :=
  ⟨h.level,h.unit,h.mark.trans (he.symm.mul_right _)⟩

theorem Row.reduce (h : Row n m k x y z) (hd : d ∣ m) : Row n d k x y z :=
  ⟨h.level.of_dvd hd,h.unit.of_isCoprime_of_dvd_left hd,h.mark.of_dvd hd⟩

end ThreeCubesResearch.Spin
