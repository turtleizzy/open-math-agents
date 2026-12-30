import Dec30QCSplRow

/-! On any plane the primitive shifted coordinate divides a single fixed integer. -/
namespace ThreeCubesResearch.QC

namespace Spl

variable {a b c d r u v l q : ℤ}

namespace Row

variable {P Q V W : Row}

def tau (P : Row) (l : ℤ) := P.x+l*P.S
def obs (P : Row) (l : ℤ) := (l^3-2)*P.S^2+3*P.y*P.z
def res (P Q : Row) (l : ℤ) := (P.cut Q l).obs l

theorem tau_lin (P Q : Row) (u v l : ℤ) :
    (lin P Q u v).tau l=u*P.tau l+v*Q.tau l := by
  simp only [tau,lin,S]
  ring

theorem congr (P Q : Row) (u v a b x y : ℤ) :
    (a*u+b*v)*(x*Q.tau l-y*P.tau l) ≡
      (a*Q.tau l-b*P.tau l)*(u*x+v*y) [ZMOD (lin P Q u v).tau l] := by
  rw [tau_lin,Int.modEq_iff_dvd]
  exact ⟨a*y-b*x,by ring⟩

theorem divides (P Q : Row) (u v a b : ℤ) (hs : (lin P Q u v).S ≠ 0)
    (h : (lin P Q u v).ok l) :
    (lin P Q u v).tau l ∣ (a*u+b*v)^2*P.res Q l := by
  let R := lin P Q u v
  let W := P.cut Q l
  let d := a*Q.tau l-b*P.tau l
  have y : (a*u+b*v)*W.y ≡ d*R.y [ZMOD R.tau l] := by
    simpa only [W,R,cut,d,tau,lin,neg_mul,mul_neg,sub_eq_add_neg,mul_comm] using
      congr (l:=l) P Q u v a b P.y Q.y
  have z : (a*u+b*v)*W.z ≡ d*R.z [ZMOD R.tau l] := by
    simpa only [W,R,cut,d,tau,lin,neg_mul,mul_neg,sub_eq_add_neg,mul_comm] using
      congr (l:=l) P Q u v a b P.z Q.z
  have t : (a*u+b*v)^2*W.obs l ≡ d^2*R.obs l [ZMOD R.tau l] := by
    have g := (((y.add z).pow 2).mul_left (l^3-2)).add ((y.mul z).mul_left 3)
    rw [Int.modEq_iff_dvd] at g ⊢
    convert g using 1
    unfold obs S
    ring
  have w : R.tau l ∣ R.obs l :=
    (dvd_mul_left _ (3:ℤ)).trans ((pair_iff.mp h).resolve_left hs)
  have m : (0:ℤ) ≡ d^2*R.obs l [ZMOD R.tau l] :=
    Int.modEq_iff_dvd.mpr (by simpa using dvd_mul_of_dvd_right w (d^2))
  have e := Int.modEq_iff_dvd.mp (m.trans t.symm)
  rw [sub_zero] at e
  exact e


theorem primitive (c : IsCoprime u v) (hs : (lin P Q u v).S ≠ 0)
    (h : (lin P Q u v).ok l) :
    (lin P Q u v).tau l ∣ P.res Q l := by
  obtain ⟨a,b,e⟩ := c
  simpa only [e,one_pow,one_mul] using divides P Q u v a b hs h

theorem bounded (c : IsCoprime u v) (hs : (lin P Q u v).S ≠ 0)
    (h : (lin P Q u v).ok l) (n : P.res Q l ≠ 0) :
    |(lin P Q u v).tau l| ≤ |P.res Q l| :=
  Int.le_of_dvd (abs_pos.mpr n) ((abs_dvd ..).mpr ((dvd_abs ..).mpr (primitive c hs h)))

theorem large (d : nz P Q) (c : IsCoprime u v) (hs : (lin P Q u v).S ≠ 0)
    (h : (lin P Q u v).ok l) (g : |P.res Q l| < |(lin P Q u v).tau l|) :
    l=2 ∧ (P.A*Q.T=Q.A*P.T ∨ P.B*Q.T=Q.B*P.T) := by
  have z : P.res Q l=0 := by
    by_contra bad
    exact g.not_ge (bounded c hs h bad)
  apply proportional d
  apply pair_iff.mpr
  right
  rw [show (P.cut Q l).x+l*((P.cut Q l).y+(P.cut Q l).z)=0 from cut_zero ..,mul_zero,
    zero_dvd_iff]
  exact z

#print axioms primitive
#print axioms bounded
#print axioms large

#print axioms divides

end Row
end Spl

end ThreeCubesResearch.QC
