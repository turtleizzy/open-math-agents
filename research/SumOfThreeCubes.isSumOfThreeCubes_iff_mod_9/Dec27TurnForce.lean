import Dec27TurnDescent

/-! The forced factorization after separating the common content of s and t. -/
namespace ThreeCubesResearch.ReciprocalPlane.Turn
open Compression

variable {a c d g n r s t p q f w : ℤ}

theorem transverse_of_primitive (h : IsCoprime d q) (hac : IsCoprime a c)
    (huv : IsCoprime (U d r g a c) (V r g a c)) :
    Transverse q (d*H a c d) (d*a*U d r g a c) := by
  intro l hl hq hd he
  have P := Nat.prime_iff_prime_int.mp hl
  have nd : ¬(l:ℤ)∣d := fun e => P.not_isUnit (h.isUnit_of_dvd' e hq)
  have hh := (P.dvd_or_dvd hd).resolve_left nd
  rw [mul_assoc] at he
  have hu := (P.dvd_or_dvd he).resolve_left nd
  have na : ¬(l:ℤ)∣a := by
    intro ha
    have hi := dvd_sub (dvd_mul_of_dvd_right (dvd_pow ha (by decide : 3≠0)) d) hh
    unfold H at hi
    rw [sub_sub_cancel] at hi
    exact P.not_isUnit (hac.isUnit_of_dvd' ha (P.dvd_of_dvd_pow hi))
  have nc : ¬(l:ℤ)∣c := by
    intro hc
    have hi := dvd_add hh (dvd_pow hc (by decide : 3≠0))
    unfold H at hi
    rw [sub_add_cancel] at hi
    exact na (P.dvd_of_dvd_pow ((P.dvd_or_dvd hi).resolve_left nd))
  have hs := dvd_mul_of_dvd_right hh g
  rw [←align d r g a c] at hs
  have hv := (P.dvd_or_dvd ((dvd_add_right hu).mp hs)).resolve_left nc
  exact P.not_isUnit (huv.isUnit_of_dvd' ((P.dvd_or_dvd hu).resolve_left na) hv)

theorem forced (hd : d≠0) (h : IsCoprime d q) (hac : IsCoprime a c)
    (huv : IsCoprime (U d r g a c) (V r g a c))
    (h3 : ((d*H (g*a) (g*c) d:ℤ):ZMod 9)^2=4)
    (pt : Point d r (g*c) (g*a) d q f w) :
    Factored f (d*H (g*a) (g*c) d) q := by
  have e := mul_left_cancel₀ hd pt.2.2.1
  have hl := pt.2.2.2.2.1
  have hc : d*H (g*a) (g*c) d=g^3*(d*H a c d) := by unfold H;ring
  rw [hc] at e h3 ⊢
  rw [show f+d*(g*a)*U d r 1 (g*a) (g*c)=1*f+g^2*(d*a*U d r g a c) by
    unfold U;ring] at hl
  exact descend pt.1 e hl (transverse_of_primitive h hac huv) h3

theorem force (hd : d≠0) (h : IsCoprime d q) (hn : norm d r s t=n)
    (hs : n∣s-1) (ht : n∣t) (h0 : t≠0)
    (h3 : ((d*H t s d:ℤ):ZMod 9)^2=4) (pt : Point d r s t d q f w) :
    Factored f (d*H t s d) q := by
  obtain ⟨a,c,g,hac,hc,ha⟩ := primitive_factor (.inr h0 : s≠0 ∨ t≠0)
  subst s t
  have hv := (oriented_seed hs ht r).2
  exact forced hd h hac (primitive hac hn hv) h3 pt

theorem neg_point (pt : Point d r s t p q f w) : Point d r s t (-p) (-q) (-f) (-w) := by
  obtain ⟨hq,hw,h1,h2,⟨X,hX⟩,⟨Z,hZ⟩⟩ := pt
  exact ⟨neg_ne_zero.mpr hq,neg_ne_zero.mpr hw,by linear_combination -h1,
    by linear_combination -h2,⟨X,by linear_combination -hX⟩,⟨Z,by linear_combination -hZ⟩⟩

#print axioms force
#print axioms neg_point
end ThreeCubesResearch.ReciprocalPlane.Turn
