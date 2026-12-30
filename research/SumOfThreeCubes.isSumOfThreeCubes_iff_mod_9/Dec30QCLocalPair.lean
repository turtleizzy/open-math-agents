import Dec30QCLocalAny

/-! Neither reconstruction of a second point requires a generic projection. -/
namespace ThreeCubesResearch.QC

namespace Local
noncomputable section
open Stride FX.Mesh DyadicCount Return
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem paired_any (s : ∀ z : ℤ, z^3 ≠ n) (small : 12*h+22 < i) (f : Box p h W) (g : Box p h v)
    (x : Fit p h (dot W U)) (y : Fit p h (dot v U)) (e : cross W v ≠ 0)
    (k : Fit p h n) (z : cube U ≡ n [ZMOD (p:ℤ)^i])
    (u : (p:ℤ)^i ∣ polar (cross W v) U) (d : 4+j*2 ≤ i) :
    ∃ P E, Raw p j (26*h+57) U P E := by
  obtain ⟨A,D,t,dn,df,ah,r⟩ := offset f g x y e
  obtain ⟨P,E,b⟩ := line_any ah ((f.cross g).mono (by omega)) (k.mono (by omega)) df dn
    s e (by omega) d r z u
  rw [show 26*h+57=13*(2*h+2)+31 by omega]
  exact ⟨_,_,b⟩

#print axioms paired_any

theorem late (s : ∀ z : ℤ, z^3 ≠ n) (pb : 0 < b)
    (f : Box p (10*b) W) (g : Box p (10*b) v)
    (x : Fit p (10*b) t) (x0 : dot W U=t) (y : Fit p (10*b) (dot v U))
    (e : cross W v ≠ 0) (k : Fit p (10*b) n) (z : cube U ≡ n [ZMOD (p:ℤ)^i])
    (u : (p:ℤ)^i ∣ polar (cross W v) U) (d : 30000*b ≤ i) :
    ∃ P E, Touch n t p b W (cross W v) U P E := by
  obtain ⟨A,D,a⟩ := paired_any s (by omega : 12*(10*b)+22 < i) f g (x0.symm ▸ x) y e k z u (by omega : 4+(10000*b)*2 ≤ i)
  obtain ⟨P,E,m,r⟩ := a.reduce (by omega : 26*(10*b)+57+5000*b ≤ 10000*b)
  have h := m.enlarge (by omega : 26*(10*b)+57 ≤ 400*b)
  have le : 10*b ≤ 400*b := by omega
  have w : (p:ℤ)^(5000*b) ∣ (p:ℤ)^i := pow_dvd_pow _ (by omega)
  refine ⟨P,E,h.nz,h.unit r (by omega),h.level (k.mono le) (z.of_dvd w) (by omega),
    h.linear (f.mono le) (x.mono le) x0 (by omega),?_,h.near.down (by omega)⟩
  exact h.polar ((f.cross g).mono (by omega)) (w.trans u) (by omega)

#print axioms late

theorem early {j : ℕ} (s : Guide n x p i (4*j) N U)
    (g : 2000*j ≤ i) (r : 100*a+100 ≤ b) (l : b < j)
    (w : Box p a W) (t0 : Fit p (4*a) t) (k : Fit p a n) (y : Box p j N)
    (z : dot W U ≡ t [ZMOD (p:ℤ)^j]) (e : dot N v=0) :
    ∃ P E, Touch n t p b W v U P E := by
  obtain ⟨P,E,h,u⟩ := s.recover (by omega) (by omega : 60*(4*j)+1500*j ≤ i) (by omega)
  obtain ⟨a0,d0⟩ := h.height k y (by omega : a+j ≤ (3*j/4)*2)
  refine ⟨P,E,h.dn,u.unit h.red (by omega),h.level,?_,h.normal v e,u.near.down (by omega)⟩
  have c := (u.near.down (by omega : j ≤ 1500*j)).dot W
  rw [MeshContact.dot_scale] at c
  apply sub_eq_zero.mp
  apply ((w.dot a0).sub (d0.mul t0)).cut (by omega : _ < j)
  exact (c.trans (z.mul_left _)).symm.dvd

#print axioms early

end
end Local

end ThreeCubesResearch.QC
