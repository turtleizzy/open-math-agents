import Dec28BinaryPrepare
import Dec27CRSplitLift
import Dec27EqSupport

/-! A split modulus with an explicit simple cube root of the level. -/
namespace ThreeCubesResearch.BinaryRoot

open CRSplit

variable {n m b q x d : ℤ}

theorem liftable_of_root (hq : 0<q) (hc : IsCoprime q 3)
    (hu : IsCoprime q x) (e : x^3=n*(1-q)) : Liftable n q := by
  refine ⟨hq.ne',?_⟩
  intro N h k hk
  have l : q∣x^3-N := by
    obtain ⟨a,ha⟩ := h
    exact ⟨a-n,by linear_combination e+ha⟩
  have u : (q.natAbs:ℤ)=q := by simp [abs_of_pos hq]
  obtain ⟨t,_,ht⟩ := lift_root (p:=q.natAbs) (a:=x) (fun y => y^3-N) (fun y => 3*y^2)
    (fun y z => ⟨3*y+z,by ring⟩) (by rwa [u]) (by
      intro y hy
      rw [u] at hy ⊢
      exact hc.mul_right (Spin.coprime_transfer hy hu).pow_right) k
  rw [u] at ht
  exact ⟨t,Int.modEq_iff_dvd.mpr (dvd_trans (pow_dvd_pow _ (by omega)) ht)⟩

def splitMod (n d : ℤ) := 1+1728*n^2*d^6

theorem split_eq (n d : ℤ) :
    splitMod n d = EqualTests.test 108 0 (4*n*d^3) := by
  unfold splitMod EqualTests.test
  ring

theorem split_support (n d : ℤ) : Split (splitMod n d) := by
  rw [split_eq]
  exact EqualTests.family_even.support _

theorem split_large (n d : ℤ) : (4*n*d^3)^2 < splitMod n d := by
  rw [split_eq]
  exact EqualTests.family_even.grow _

theorem split_liftable (n d : ℤ) : Liftable n (splitMod n d) := by
  apply liftable_of_root (x:= -12*n*d^2)
    (lt_of_le_of_lt (sq_nonneg _) (split_large n d)) (split_support n d).three
  · exact ⟨1,144*n*d^4,by unfold splitMod;ring⟩
  unfold splitMod
  ring

#print axioms split_liftable
#print axioms split_support

end ThreeCubesResearch.BinaryRoot
