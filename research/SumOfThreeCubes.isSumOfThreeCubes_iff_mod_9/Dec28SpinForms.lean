import Dec28SpinSystem
import Dec27TransferBasic

/-! Congruences on the two integer quadratics and the Eisenstein cubic. -/
namespace ThreeCubesResearch.Spin
open Matrix Dec26GCMatrix NormGrid

open EisensteinResidual QuadraticAlgebra
open ResidualTransfer (Rel)

variable {m n n' d k : ℤ} {L h u v L' h' u' v' : Eis}

def cross (h v : Eis) : ℤ := h.re*v.im-h.im*v.re

theorem cross_congr (a : Rel m h h') (b : Rel m v v') :
    cross h v ≡ cross h' v' [ZMOD m] :=
  (a.1.mul b.2).sub (a.2.mul b.1)

theorem polar_congr (a : Rel m h h') (b : Rel m v v') :
    polar h v ≡ polar h' v' [ZMOD m] :=
  ((((a.1.mul_left 2).mul b.1).sub (a.1.mul b.2)).sub
    (a.2.mul b.1)).add ((a.2.mul_left 2).mul b.2)

theorem low_congr (r : n ≡ n' [ZMOD m]) (b : Rel m L L') (a : Rel m h h')
    (c : Rel m u u') (e : Rel m v v') :
    lowForm n L h u v ≡ lowForm n' L' h' u' v' [ZMOD m] :=
  ((r.mul a.norm).sub (polar_congr a b)).add (polar_congr c e)

theorem high_congr (r : n ≡ n' [ZMOD m]) (b : Rel m L L') (a : Rel m h h')
    (c : Rel m u u') (e : Rel m v v') :
    highForm n L h u v ≡ highForm n' L' h' u' v' [ZMOD m] :=
  (polar_congr (((Rel.cast r).mul a).sub b) e).add c.norm

theorem add_congr (a : Rel m h h') (b : Rel m v v') : Rel m (h+v) (h'+v') :=
  ⟨a.1.add b.1,a.2.add b.2⟩

theorem det_congr (r : n ≡ n' [ZMOD m]) (b : Rel m L L') (a : Rel m h h')
    (c : Rel m u u') (e : Rel m v v') :
    Rel m (detForm n L h u v) (detForm n' L' h' u' v') := by
  have t := Rel.cast r
  have j : Rel m (3:Eis) 3 := Rel.refl _
  exact (add_congr (add_congr (add_congr (((t.pow 2).mul (a.pow 3)).sub
    (((j.mul t).mul b).mul (a.pow 2))) ((j.mul (b.pow 2)).mul a)) (c.pow 3))
    (t.mul (e.pow 3))).sub (((j.mul ((t.mul a).sub b)).mul c).mul e)

structure Near (n m k : ℤ) (L h u v : Eis) : Prop where
  low : lowForm n L h u v ≡ 0 [ZMOD m]
  high : highForm n L h u v ≡ -2 [ZMOD m]
  det : Rel m (detForm n L h u v) 1
  area : cross h v ≡ k [ZMOD m]

theorem Near.move (s : Near n m k L h u v)
    (b : Rel m L' L) (a : Rel m h' h) (c : Rel m u' u) (e : Rel m v' v) :
    Near n m k L' h' u' v' :=
  ⟨(low_congr (Int.ModEq.refl _) b a c e).trans s.low,
   (high_congr (Int.ModEq.refl _) b a c e).trans s.high,
   (det_congr (Int.ModEq.refl _) b a c e).trans s.det,
   (cross_congr a e).trans s.area⟩

theorem Near.reduce (s : Near n m k L h u v) (hd : d ∣ m) :
    Near n d k L h u v :=
  ⟨s.low.of_dvd hd,s.high.of_dvd hd,⟨s.det.1.of_dvd hd,s.det.2.of_dvd hd⟩,
    s.area.of_dvd hd⟩

end ThreeCubesResearch.Spin
