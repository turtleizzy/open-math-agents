import Dec30QCLocalOverlap

/-! At an irrational local point, a uniformly short tail would have independent endpoint observations on every long interval. -/
namespace ThreeCubesResearch.QC

namespace Local
noncomputable section
open Stride FX.Mesh DyadicCount Return
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

variable {B C : ℕ → Vec}

theorem Overlap.late (e : Overlap n T p a b i B C W) (s : 100000*b ≤ i+1) : False := by
  have g := e.stop.run.good
  have d := e.stop.deep
  have h := e.turn.lo
  have m := guide e.stop.core g (by omega) e.stop.last
  have l := (e.turn.run.short _ (by omega : b ≤ i+1)).ann g.prime e.ann
  have y := (level g.window.row g.prime (i+1)).of_dvd (pow_dvd_pow (p:ℤ)
    (by omega : (i+1)/3 ≤ i+1))
  obtain ⟨P,E,u⟩ := Local.late g.window.nc e.turn.run.good.window.hp
    (m.hw.mono (by omega)) (e.box.mono (by have := e.turn.run.good.huge;omega))
    (m.ht.mono (by omega)) e.old e.new (e.stop.fresh e.turn.run) (g.fn.mono (by omega)) y l
    (by omega)
  exact e.clash (u.change (deeper g.window.row g.prime (by omega)))

theorem Overlap.early (e : Overlap n T p a b i B C W) (s : i+1 ≤ 100000*b) : False := by
  have g := e.stop.run.good
  have d := e.stop.deep
  have h := e.turn.lo
  have a0 := g.huge
  have m := guide e.stop.core g (by omega) e.stop.last
  have y := e.turn.run.short _ (by omega : b ≤ i+1)
  obtain ⟨N,c,v⟩ := y.core
  have z := (e.turn.run.short _ (by omega : b ≤ 10000000000*b)).follow g.window.row g.prime
    (along y.nz (flip_cross e.turn.pair) v) (by omega : 2000*(i+1) ≤ 10000000000*b/3)
  have k := guide c (e.turn.run.guard _ (by omega)) (by omega) z
  have u := (deeper g.window.row g.prime (by omega : i+1 ≤ 2000*(i+1))).dot W
  rw [e.old] at u
  have w : dot N (cross W (C (3*b+3)))=0 := by
    obtain ⟨j,l⟩ := exists_coord y.nz
    apply (mul_eq_zero.mp (show C (i+1) j * dot N (cross W (C (3*b+3)))=0 from ?_)).resolve_left l
    rw [swap_dot N,← MeshContact.dot_scale,show C (i+1) j • N=N j • C (i+1) by
      ext r; exact (cross_coord v j r).trans (mul_comm _ _),MeshContact.dot_scale,e.ann,mul_zero]
  obtain ⟨P,E,o⟩ := Local.early k le_rfl (by omega) (by omega : b < i+1)
    (e.stop.core.box g.prime) m.ht g.fn (c.box g.prime) u w
  exact e.clash (o.change (deeper g.window.row g.prime (by omega)))


theorem Walk.split (r : Walk n T p a B) : cross (B a) (B (10000000000*a)) ≠ 0 := by
  intro d
  obtain ⟨b,W,v⟩ := r.boundary d
  obtain ⟨i,C,h⟩ := v.joint
  exact (le_total (100000*b) (i+1)).elim h.late h.early

#print axioms Walk.split

end
end Local

end ThreeCubesResearch.QC
