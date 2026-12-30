import Dec30QCDrawPair
import Dec30QCDrawAnchor

/-! Lifting simultaneous slope choices to arbitrarily high precision. -/
namespace ThreeCubesResearch.QC

namespace Draw

open Stride FX.Mesh

variable {m G a b : ℤ}

structure Clean (m c G a b : ℤ) : Prop where
  base : ∃ u v w : ℤ,
    m ≡ u^3+v^3+w^3 [ZMOD G] ∧
    IsCoprime (2*c^2*u) G ∧ IsCoprime (2*c^2*v) G ∧
    c^2*u^2 ≡ a*w^2 [ZMOD G] ∧ c^2*v^2 ≡ b*w^2 [ZMOD G]

structure Fits (A : Anchor m) (G a b : ℤ) : Prop where
  cp : IsCoprime (A.B:ℤ) G
  x : A.x^2 ≡ a [ZMOD (A.B:ℤ)^4]
  y : A.y^2 ≡ b [ZMOD (A.B:ℤ)^4]
  clean : Clean m A.c G a b

variable {A : Anchor m}

theorem Fits.seed (h : Fits A G a b) :
    ∃ x y z d, Seed m A.c A.B (A.B*G) a b x y z d := by
  obtain ⟨u,v,w,f,cu,cv,e,r⟩ := h.clean.base
  have get := pair_crt (show IsCoprime ((A.B:ℤ)^4) G from h.cp.pow_left)
  obtain ⟨x,ex,fx⟩ := get A.x u
  obtain ⟨y,ey,fy⟩ := get A.y v
  obtain ⟨z,ez,fz⟩ := get A.c w
  obtain ⟨d,ed,fd⟩ := get A.d 1
  have unit : IsCoprime d ((A.B:ℤ)*G) :=
    (coprime_of_same A.cp (ed.of_dvd (dvd_pow_self _ (by decide)))).mul_right
      (coprime_of_same (show IsCoprime (1:ℤ) G from ⟨1,0,by ring⟩) fd)

  refine ⟨x,y,z,d, merge_square h.cp h.x ex ez e fx fz,
    merge_square h.cp h.y ey ez r fy fz,?_,
    reserve (coprime_of_same cu (fx.mul_left _)) A.dx (ex.mul_left _),
    reserve (coprime_of_same cv (fy.mul_left _)) A.dy (ey.mul_left _),
    reserve_scale unit A.dm, unit⟩
  rw [show (A.B:ℤ)^2*(A.B*G)=(A.B:ℤ)^3*G by ring]
  apply merge_pair h.cp.pow_left
  · apply Int.ModEq.of_dvd (pow_dvd_pow _ (by decide : 3 ≤ 4))
    apply ((ed.pow 3).symm.mul_left _).trans
    rw [A.hit]
    exact ((ex.pow 3).add (ey.pow 3)).add (ez.pow 3)
  apply ((fd.pow 3).symm.mul_left _).trans
  rw [one_pow,mul_one]
  exact f.trans (((fx.pow 3).add (fy.pow 3)).add (fz.pow 3))

theorem Fits.shift (h : Fits A G a b) {u v : ℤ}
    (ex : a ≡ u [ZMOD (A.B:ℤ)^4*G]) (ey : b ≡ v [ZMOD (A.B:ℤ)^4*G]) : Fits A G u v := by
  refine ⟨h.cp,h.x.trans (ex.of_mul_right _),h.y.trans (ey.of_mul_right _),?_⟩
  obtain ⟨r,s,t,hit,cu,cv,e,f⟩ := h.clean.base
  exact ⟨r,s,t,hit,cu,cv,e.trans ((ex.of_mul_left _).mul_right _),
    f.trans ((ey.of_mul_left _).mul_right _)⟩

theorem Fits.build (h : Fits A G a b) {L : ℕ} {k : ℕ}
    (d : (L:ℤ) ∣ ((A.B:ℤ)*G)^k) :
    ∃ X, m ≡ cube X [ZMOD (L:ℤ)] ∧ Aligned L A.c a b X := by
  obtain ⟨_,_,_,_,s⟩ := h.seed
  obtain ⟨X,u,e,f⟩ := s.build k
  exact ⟨X,u.of_dvd d,e.of_dvd d,f.of_dvd d⟩

#print axioms Fits.shift
#print axioms Fits.build

end Draw

end ThreeCubesResearch.QC
