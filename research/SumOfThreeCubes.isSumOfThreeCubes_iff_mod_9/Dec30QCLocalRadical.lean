import Dec30QCReturnInfinity
import Dec30QCTunnelThree

/-! The noncube assumption removes all distinctness requirements in the radical recovery formula. -/
namespace ThreeCubesResearch.QC

namespace Local
noncomputable section
open Stride FX.Mesh DyadicCount Return
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem component_ne (nc : ∀ z : ℤ, z^3 ≠ n) (nt : t ≠ 0) (u : test n x y z=0) :
    component n t x y z ≠ 0 := by
  have nn : n ≠ 0 := fun d => nc 0 (by simp [d])
  have no (r : ℤ) (h : n^2*t^3-(n*r)^3=0) : False := by
    have e : t^3=n*r^3 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 nn)
      linear_combination h
    have w : r ≠ 0 := fun f => (pow_ne_zero 3 nt) (by simpa [f] using e)
    exact Rotor.nocube_scale nc w t e
  unfold test at u
  unfold component
  intro k
  rcases mul_eq_zero.mp u with g|g
  · have j := (mul_eq_zero.mp g).resolve_left (by decide)
    exact no z (by linear_combination k-j)
  · exact no y (by linear_combination k-g)

theorem coord_recover {v : ℤ} (a : Fit p h n) (b : Fit p h t) (r : Fit p h x)
    (s : Fit p h y) (f : Fit p h z) (hh : 0 < h) (hi : 20*h < i)
    (nc : ∀ z : ℤ, z^3 ≠ n) (nt : t ≠ 0) (zx : x=0 → (p:ℤ)^i ∣ u)
    (e : u^3+v^3+w^3 ≡ n [ZMOD (p:ℤ)^i]) (a0 : n*x ≡ t*u^2 [ZMOD (p:ℤ)^i])
    (a1 : n*y ≡ t*v^2 [ZMOD (p:ℤ)^i]) (a2 : n*z ≡ t*w^2 [ZMOD (p:ℤ)^i]) :
    ∃ D X : ℤ, D ≠ 0 ∧ Fit p (20*h) D ∧ Fit p (20*h) X ∧ X ≡ D*u [ZMOD (p:ℤ)^i] := by
  by_cases g : x=0
  · exact ⟨1,0,by decide,(Fit.lit a.prime (by decide)).mono (by omega),
      (Fit.lit a.prime (by decide)).mono (by omega),
      by rw [one_mul];exact (Int.modEq_zero_iff_dvd.mpr (zx g)).symm⟩
  obtain ⟨num,den,j⟩ := radical_size a b r s f hh
  obtain ⟨x0,y0⟩ := recovery e a0 a1 a2
  have nn : n ≠ 0 := fun d => nc 0 (by simp [d])
  have ne : component n t x y z ≠ 0 := by
    intro q
    rw [q,zero_mul,zero_mul,zero_mul] at y0
    exact component_ne nc nt (j.cut hi (Int.modEq_zero_iff_dvd.mp y0)) q
  exact ⟨_,_,mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) nn)
    (pow_ne_zero _ nt)) (mul_ne_zero nn g)) ne,den,num,x0⟩

#print axioms component_ne
#print axioms coord_recover
end
end Local

end ThreeCubesResearch.QC
