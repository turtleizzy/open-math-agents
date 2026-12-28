import Dec27CRSharp
import Dec27TransferVary

/-! An independent prescription for the cube base at split primes. -/
namespace ThreeCubesResearch.CRSplit.Full

structure Prescription (b : ℤ) (d e : ℕ) (y : ℤ) : Prop where
  pos : 0<e
  split : Split (e:ℤ)
  avoid : e.Coprime (42*b.natAbs*d)
  left : IsCoprime (e:ℤ) (y^3+8*b)
  right : IsCoprime (e:ℤ) (y^3-b)

variable {b h y a : ℤ} {d e p : ℕ}

theorem Prescription.small (q : Prescription b d e y) (pp : p.Prime) (pe : p∣e) :
    3<p ∧ p≠7 ∧ ¬(p:ℤ)∣b ∧ ¬p∣d := by
  have nd := pp.coprime_iff_not_dvd.mp (q.avoid.of_dvd_left pe)
  have nb : ¬p∣b.natAbs := fun t => nd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right t 42) _)
  have np : p≠7 := by
    rintro rfl
    exact nd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _)
  exact ⟨split_gt pp (q.split p pp (by exact_mod_cast pe)),np,
    fun t => nb (by simpa using Int.natAbs_dvd_natAbs.mpr t),
    fun t => nd (dvd_mul_of_dvd_right t _)⟩

theorem Prescription.coprime (q : Prescription b d e y) :
    IsCoprime (e:ℤ) (2*modulus b d) := by
  have t : IsCoprime (e:ℤ) (42*b*d) := by
    rw [Int.isCoprime_iff_nat_coprime]
    simpa [Int.natAbs_mul] using q.avoid
  rw [show 2*modulus b d=3*(42*b*d) by unfold modulus;ring]
  exact q.split.three.mul_right t

theorem Input.around (f : Input b d h) (ha : 0<a)
    (s : a ≡ h [ZMOD 2*modulus b d]) : Input b d a := by
  have g := s.of_dvd (dvd_mul_left _ _ : modulus b d∣2*modulus b d)
  refine ⟨f.plan,ha,(s.of_dvd (dvd_mul_right _ _)).trans f.two,
    (g.of_dvd (mod_three b d)).trans f.three,?_,?_,?_,?_⟩
  · exact fun t => (g.of_dvd (show (9:ℤ)∣modulus b d by
      unfold modulus;exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
      ).trans (f.nine t)
  · have e : a ≡ h [ZMOD ((7:ℕ):ℤ)] := g.of_dvd (by simpa using mod_seven b d)
    exact ((ZMod.intCast_eq_intCast_iff _ _ 7).mpr e).trans f.at7
  · intro p pp gt pd
    exact (g.of_dvd (dvd_trans pd (mod_level b d))).trans (f.atB p pp gt pd)
  exact (g.of_dvd (mod_multi b d)).dvd_iff.mpr f.atD

theorem Prescription.input (q : Prescription b d e y) (f : Plan b d) :
    ∃ h, Input b d h ∧ -2*h ≡ y [ZMOD e] ∧ IsCoprime (h^3-b) (e:ℤ) := by
  obtain ⟨h,ih⟩ := f.input
  obtain ⟨r,t,eq⟩ := q.split.two
  obtain ⟨v,hv,gv⟩ := NormLift.crt q.coprime (-t*y) h
  let M := (e:ℤ)*(2*modulus b d)
  have ne : M≠0 := by
    have en := q.pos
    have dn := f.pos
    have bn := f.nz
    unfold M modulus
    positivity
  obtain ⟨a,ha,pa⟩ := ResidualTransfer.large_lift v |M| 0 (abs_pos.mpr ne)
  have ga : a ≡ v [ZMOD M] := ha.of_dvd (by
    rcases le_total 0 M with w|w
    · rw [abs_of_nonneg w]
    rw [abs_of_nonpos w]
    exact dvd_neg.mpr (dvd_refl _))
  have ia := ih.around pa ((ga.of_dvd (dvd_mul_left _ _)).trans gv.symm)
  have ta : -2*a ≡ y [ZMOD e] := by
    apply (((ga.of_dvd (dvd_mul_right _ _)).trans hv.symm).mul_left (-2)).trans
    exact Int.modEq_iff_dvd.mpr ⟨r*y,by linear_combination -y*eq⟩
  refine ⟨a,ia,ta,?_⟩
  have db : (-8)*(a^3-b) ≡ y^3+8*b [ZMOD e] := by
    rw [show (-8)*(a^3-b)=(-2*a)^3+8*b by ring]
    exact (ta.pow 3).add_right _
  exact (cp_congr db q.left.symm).of_mul_left_right

theorem inverse_target (s : Split (e:ℤ)) (g : -2*h ≡ y [ZMOD e]) (b : ℤ) :
    ∃ v : ℤ, 4*(h^3-b)*y ≡ h^4+8*b*h+3*v^2 [ZMOD e] := by
  obtain ⟨j,f⟩ := s.sqrt
  refine ⟨j*h^2,?_⟩
  apply (g.symm.mul_left (4*(h^3-b))).trans
  rw [show 4*(h^3-b)*(-2*h)=h^4+8*b*h+3*((-3)*(h^2)^2) by ring,mul_pow]
  exact ((f.symm.mul_right _).mul_left 3).add_left _

#print axioms Prescription.input
#print axioms inverse_target
end ThreeCubesResearch.CRSplit.Full
