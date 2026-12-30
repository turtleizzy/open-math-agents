import Dec30QCReturnOffset

/-! Recovering a second rational point from a late change of the short gradient direction. -/
namespace ThreeCubesResearch.QC

namespace Return
noncomputable section
open Stride FX.Mesh DyadicCount
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

structure Touch (n t : ℤ) (p b : ℕ) (W v U P : Vec) (E : ℤ) : Prop where
  en : E ≠ 0
  unit : ¬ (p:ℤ) ∣ E
  level : cube P=n*E^3
  plane : dot W P=E*t
  tangent : polar v P=0
  close : Near p (b+1) P (E • U)

theorem Touch.change (a : Touch n t p b W v U P E) (e : Near p (b+1) U V) :
    Touch n t p b W v V P E :=
  ⟨a.en,a.unit,a.level,a.plane,a.tangent,a.close.trans (e.scale E)⟩

theorem Raw.enlarge (a : Raw p i h U A D) (b : h ≤ k) : Raw p i k U A D :=
  ⟨a.nz,a.fd.mono b,a.fa.mono b,a.near⟩

theorem touch_late (s : Simple W) (pb : 0 < b)
    (f : Box p (10*b) W) (g : Box p (10*b) v)
    (x : Fit p (10*b) t) (x0 : dot W U=t) (y : Fit p (10*b) (dot v U))
    (e : cross W v ≠ 0) (k : Fit p (10*b) n) (z : cube U ≡ n [ZMOD (p:ℤ)^i])
    (u : (p:ℤ)^i ∣ polar (cross W v) U) (d : 30000*b ≤ i) :
    ∃ P E, Touch n t p b W (cross W v) U P E := by
  obtain ⟨A,D,a⟩ := paired_raw s f g (x0.symm ▸ x) y e k z u (by omega : 4+(10000*b)*2 ≤ i)
  obtain ⟨P,E,m,r⟩ := a.reduce (by omega : 26*(10*b)+57+5000*b ≤ 10000*b)
  have h := m.enlarge (by omega : 26*(10*b)+57 ≤ 400*b)
  have le : 10*b ≤ 400*b := by omega
  have w : (p:ℤ)^(5000*b) ∣ (p:ℤ)^i := pow_dvd_pow _ (by omega)
  refine ⟨P,E,h.nz,h.unit r (by omega),h.level (k.mono le) (z.of_dvd w) (by omega),
    h.linear (f.mono le) (x.mono le) x0 (by omega),?_,h.near.down (by omega)⟩
  exact h.polar ((f.cross g).mono (by omega)) (w.trans u) (by omega)

#print axioms touch_late

end
end Return

end ThreeCubesResearch.QC
