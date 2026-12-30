import Dec30QCImage
import Dec26TripleReciprocity

/-! The marked homogeneous numerator has extra divisibility at three because
the sum of the first two output coordinates is a unit there. -/
namespace ThreeCubesResearch.QC

open TripleReciprocity

variable {a b c m r s i j l w : ℤ}

theorem hard_mark (hm : ¬3∣m) (hc : ¬3∣c) : Hard (3*m*c^3) := by
  have hn : ¬3∣c^3 := mt Int.prime_three.dvd_of_dvd_pow hc
  have hu : ¬3∣(m*c^3) := mt Int.prime_three.dvd_or_dvd (not_or.mpr ⟨hm,hn⟩)
  unfold Hard
  rw [mul_assoc]
  omega

theorem divisor {e : ℕ} (hm : ¬3∣m) (hc : ¬3∣c) (hb : b≠0) (hr : r≠0) (hs : s≠0)
    (h : Image a b r s c m i j l) (hd : (3:ℤ)^e ∣ hNum a b) :
    ¬3∣i+j ∧ 3^(3*e+4)*s^9 ∣ (i+j)*pNum a b (3*m*r^3) s := by
  obtain ⟨eq,hp,hq⟩ := image_eq hb hr hs h
  obtain ⟨h₁,h₂,_,_⟩ := hard_residues (hard_mark hm hc) eq
  have nc : 2*c≠0 := mul_ne_zero (by decide) (fun h₀ => hc (h₀.symm ▸ dvd_zero _))
  have he : (i+j)*pNum a b (3*m*r^3) s =
      36*(i-j)*hNum a b^3*(3*m*r^3)*(s^3-3*m*r^3)*s^9 := by
    apply mul_left_cancel₀ nc
    linear_combination (i+j)*hp+(i-j)*hq
  obtain ⟨d,hd⟩ := hd
  obtain ⟨k,hk⟩ := h₁
  refine ⟨h₂, 4*k*d^3*m*r^3*(s^3-3*m*r^3),?_⟩
  rw [he,hd,hk,pow_add,Nat.mul_comm 3 e,pow_mul]
  ring

theorem regular_scale (hm : ¬3∣m) (hc : ¬3∣c) (hb : b≠0) (hr : r≠0) (hs : s≠0)
    (h : Image a b r s c m i j l) :
    ¬3∣i+j ∧ 3^10*s^9 ∣ (i+j)*pNum a b (3*m*r^3) s := by
  apply divisor (e:=2) hm hc hb hr hs h
  refine ⟨a*b^2*(a^3-b^3)*(a^6-20*a^3*b^3-8*b^6),?_⟩
  unfold hNum
  ring

theorem shifted_scale (hm : ¬3∣m) (hc : ¬3∣c) (hb : b≠0) (hr : r≠0) (hs : s≠0)
    (h : Image a b r s c m i j l) (hw : a^3=b^3+9*w) :
    ¬3∣i+j ∧ 3^25*s^9 ∣ (i+j)*pNum a b (3*m*r^3) s := by
  apply divisor (e:=7) hm hc hb hr hs h
  refine ⟨a*b^2*w*(-b^6-6*w*b^3+3*w^2),?_⟩
  unfold hNum
  rw [show a^6=(a^3)^2 by ring,hw]
  ring

#print axioms divisor
#print axioms regular_scale
#print axioms shifted_scale

end ThreeCubesResearch.QC
