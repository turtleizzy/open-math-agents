import Dec30QCLeapCrossing

/-! A sufficiently late switch gives an exact rational tangency by a multiple-root computation on the fixed line. -/
namespace ThreeCubesResearch.QC

namespace Leap
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

def middle (I a : ℕ) := 10000*(I+100*a)

theorem Axis.late (e : Axis n T p b a I r q W V) (l : middle I a ≤ j)
    (h : j ≤ limit I a) (z : On T r q W V (atDepth T p j)) :
    Tangency n (dot W (T r)) (dot V (T q)) W V := by
  have ap := e.pos
  unfold middle at l
  have x := e.t
  have y := e.w
  rw [← z.1] at x
  rw [← z.2] at y
  have left := e.first.mono (by omega : a ≤ 4*I+4*a)
  have right := e.second.mono (by omega : I ≤ 4*I+4*a)
  have d := e.relation h
  have v := Return.level e.row e.prime j
  obtain ⟨P,E,u⟩ := Local.paired_any e.nc (by omega) left right (x.mono (by omega))
    y e.pair (e.level.mono (by omega)) v d (by omega : 4+1000*(I+100*a)*2 ≤ j)
  have m := u.enlarge (by omega : 26*(4*I+4*a)+57 ≤ 200*(I+100*a))
  have k : (p:ℤ)^(1000*(I+100*a)) ∣ (p:ℤ)^j := pow_dvd_pow _ (by omega)
  refine ⟨P,E,m.nz,m.level (e.level.mono (by omega)) (v.of_dvd k) (by omega),
    m.linear (e.first.mono (by omega)) (e.t.mono (by omega)) z.1 (by omega),
    m.linear (e.second.mono (by omega)) (e.w.mono (by omega)) z.2 (by omega),?_⟩
  exact m.polar ((e.first.cross e.second).mono (by omega)) (k.trans d) (by omega)

#print axioms Axis.late
end
end Leap

end ThreeCubesResearch.QC
