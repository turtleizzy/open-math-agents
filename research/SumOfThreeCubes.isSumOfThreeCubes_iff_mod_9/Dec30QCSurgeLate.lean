import Dec30QCSurgeSwitch

/-! Height-controlled tangent from a late change in the projected run. -/
namespace ThreeCubesResearch.QC

namespace Surge
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim Leap
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem fit_into (e : Fit p i x) (top : p^(limit I a) ≤ 2^h) (l : i ≤ limit I a) :
    Fit 2 h x := ⟨Nat.prime_two,e.le.trans
      (by exact_mod_cast (Nat.pow_le_pow_right e.prime.pos l).trans top)⟩

theorem Route.relation (e : Route n T p b a I r q W V) (l : j ≤ limit I a) :
    (p:ℤ)^j ∣ polar (cross W V) (atDepth T p j) := by
  have k : j ≤ 2*limit I a := by omega
  have d := (deeper e.row e.prime k).polar (cross W V)
  exact (dvd_sub_right ((pow_dvd_pow _ k).trans e.ann)).mp d.symm.dvd

theorem Route.late (e : Route n T p b a I r q W V) (top : p^(limit I a) ≤ 2^h) (l : middle I a ≤ j)
    (jh : j ≤ limit I a) (z : On T r q W V (atDepth T p j)) :
    Touch n (dot W (T r)) (dot V (T q)) W V h := by
  have ap := e.pos
  unfold middle at l
  have x := e.t
  have y := e.w
  rw [← z.1] at x
  rw [← z.2] at y
  have left := e.first.mono (by omega : a ≤ 8*I+4*a)
  have right := e.second.mono (by omega : 2*I ≤ 8*I+4*a)
  have d := e.relation jh
  have v := Return.level e.row e.prime j
  obtain ⟨P,E,u⟩ := Local.paired_any (e.guard a le_rfl).window.nc (by omega) left right (x.mono (by omega))
    y e.pair (e.level.mono (by omega)) v d (by omega : 4+1000*(I+100*a)*2 ≤ j)
  have m := u.enlarge (by omega : 26*(8*I+4*a)+57 ≤ 220*(I+100*a))
  have k : (p:ℤ)^(1000*(I+100*a)) ∣ (p:ℤ)^j := pow_dvd_pow _ (by omega)
  refine ⟨P,E,m.nz,m.level (e.level.mono (by omega)) (v.of_dvd k) (by omega),
    m.linear (e.first.mono (by omega)) (e.t.mono (by omega)) z.1 (by omega),
    m.linear (e.second.mono (by omega)) (e.w.mono (by omega)) z.2 (by omega),?_,?_,?_⟩
  · exact m.polar ((e.first.cross e.second).mono (by omega)) (k.trans d) (by omega)


  · exact fun i => fit_into (m.fa i) top (by unfold limit;omega)
  exact fit_into m.fd top (by unfold limit;omega)

#print axioms Route.relation
#print axioms Route.late
end
end Surge

end ThreeCubesResearch.QC
