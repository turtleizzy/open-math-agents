import Dec30QCLocalPersistent

/-! Any tail of uniformly short observations at an unrepresented level gives a rational local point. -/
namespace ThreeCubesResearch.QC

namespace Local
noncomputable section
open Stride FX.Mesh DyadicCount Return
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

variable {B : ℕ → Vec}

theorem Walk.false (r : Walk n T p a B) : False := by
  have g := r.good
  have y := g.huge
  let h := 5*endpoint a
  have k : a ≤ endpoint a := by unfold endpoint;omega
  have u := r.start.box g.prime
  have v := (r.short _ k).box g.prime
  have ga := u.dot (g.box le_rfl)
  have gb := v.dot (g.box k)
  apply r.free
  apply lock (h:=26*h+57) g.window.row g.prime
  intro j
  obtain ⟨i,s,d⟩ := r.visit (by omega : a ≤ a+100*h+10*j+100)
  have z := (r.short i (by omega)).ann g.prime (r.axis (by omega : a ≤ i))
  have f : a ≤ h := by unfold h;omega
  have w : endpoint a ≤ h := by unfold h;omega
  have l := (level g.window.row g.prime i).of_dvd (pow_dvd_pow (p:ℤ)
    (by omega : i/3 ≤ i))
  obtain ⟨A,D,t⟩ := paired_any g.window.nc (by omega : 12*h+22 < i/3)
    (u.mono (by omega)) (v.mono (by omega))
    (by rw [d.1];exact ga.mono (by unfold h;omega))
    (by rw [d.2];exact gb.mono (by unfold h;omega))
    r.split (g.fn.mono f) l z (by omega : 4+j*2 ≤ i/3)
  exact ⟨A,D,move g.window.row g.prime t le_rfl (by omega)⟩

#print axioms Walk.false
end
end Local

end ThreeCubesResearch.QC
