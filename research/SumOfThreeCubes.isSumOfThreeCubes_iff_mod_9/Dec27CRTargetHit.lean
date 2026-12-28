import Dec27CRTargetFrame

/-! A split-prime prescription on the initial value of the quadratic. -/
namespace ThreeCubesResearch.CRSplit.Full
open Whole

variable {b h H K B C D t z y v : ℤ} {d e : ℕ}

theorem Frame.recover_aux (g : Frame b d h H K B C D t z)
    {q : ℤ} (hk : K ≡ h*H [ZMOD q]) (cp : IsCoprime q D)
    (goal : 4*(h^3-b)*y ≡ h^4+8*b*h+3*v^2 [ZMOD q])
    (ht : t ≡ H^2*v [ZMOD q]) : z ≡ y [ZMOD q] := by
  have hb : B ≡ (h^3-b)*H^3 [ZMOD q] := by
    rw [g.c.s.e,sub_mul,←mul_pow]
    exact (hk.pow 3).sub_right _
  have hd : D*y ≡ H^4*(4*(h^3-b)*y) [ZMOD q] := by
    rw [g.c.de,show H^4*(4*(h^3-b)*y)=4*((h^3-b)*H^3*H)*y by ring]
    exact ((hb.mul_right H).mul_left 4).mul_right y
  have hc : D*z ≡ H^4*(h^4+8*b*h+3*v^2) [ZMOD q] := by
    rw [g.c.e,g.c.ce,show H^4*(h^4+8*b*h+3*v^2)=
      (h*H)^4+8*b*(h*H)*H^3+3*(H^2*v)^2 by ring]
    exact ((hk.pow 4).add ((hk.mul_left (8*b)).mul_right (H^3))).add ((ht.pow 2).mul_left 3)
  have e := hc.trans ((goal.mul_left (H^4)).symm.trans hd.symm)
  apply Int.modEq_iff_dvd.mpr
  apply cp.dvd_of_dvd_mul_left
  rw [mul_sub]
  exact e.dvd

theorem Prescription.frame (q : Prescription b d e y) (f : Plan b d) :
    ∃ h H K B C D t z, Frame b d h H K B C D t z ∧ z ≡ y [ZMOD e] := by
  obtain ⟨h,ih,hy,cp⟩ := q.input f
  have ne : modulus b d*e≠0 := by
    have en := q.pos
    have dn := f.pos
    have bn := f.nz
    unfold modulus
    positivity
  obtain ⟨H,K,B,C,D,t,z,g,hk,ec⟩ := ih.frame_extend ne (dvd_mul_right _ _)
    (ih.cop_mod.mul_right cp)
  have cd : IsCoprime (e:ℤ) D := by
    rw [g.c.de]
    have c4 : IsCoprime (e:ℤ) 4 := by simpa using q.split.two.pow_right (n:=2)
    exact c4.mul_right (ec.symm.of_isCoprime_of_dvd_left (dvd_mul_left _ _))
  obtain ⟨v,ev⟩ := inverse_target q.split hy b
  obtain ⟨x,w,eq⟩ := cd
  let r := w*(H^2*v-t)
  refine ⟨_,_,_,_,_,_,_,_,g.move r,?_⟩
  apply (g.move r).recover_aux (hk.of_dvd (dvd_mul_left _ _)) ⟨x,w,eq⟩ ev
  exact Int.modEq_iff_dvd.mpr ⟨x*(H^2*v-t),by unfold r;linear_combination -(H^2*v-t)*eq⟩

theorem Prescription.one (b : ℤ) (d : ℕ) (y : ℤ) : Prescription b d 1 y := by
  refine ⟨by decide,?_,by simp,⟨1,0,by simp⟩,⟨1,0,by simp⟩⟩
  intro p pp dv
  exact ((Nat.prime_iff_prime_int.mp pp).not_isUnit (isUnit_of_dvd_one (by simpa using dv))).elim

#print axioms Prescription.frame
#print axioms Prescription.one
end ThreeCubesResearch.CRSplit.Full
