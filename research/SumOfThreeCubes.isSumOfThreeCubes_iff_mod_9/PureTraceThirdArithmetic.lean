module

public import Mathlib.NumberTheory.FLT.Three
public import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

namespace ThreeCubesResearch.PureTraceThird

private theorem coprime_three {a : ℤ} (ha : ¬(3:ℤ)∣a) : IsCoprime a 3 := by
  by_cases h : a%3=1
  · exact ⟨1,-(a/3),by omega⟩
  · exact ⟨-1,a/3+1,by omega⟩

private theorem coprime_factors (u v : ℤ) (hc : IsCoprime u v)
    (ha : ¬(3:ℤ)∣u^3+v^3) : IsCoprime (u^3+v^3) (4*u^3+v^3) := by
  suffices h : IsCoprime (u^3+v^3) (3*u^3 + 1*(u^3+v^3)) by
    convert h using 1; ring
  apply IsCoprime.add_mul_right_right
  apply (coprime_three ha).mul_right
  have h := hc.symm.pow (m:=3) (n:=3)
  simpa [add_comm] using (IsCoprime.add_mul_right_left (z:=1) h)

private theorem no_nine {a : ℤ} (ha : ¬(3:ℤ)∣a) (q : ℚ) :
    q^3 ≠ ((9*a:ℤ):ℚ) := by
  intro h
  have eqn := congrArg Rat.num h
  simp only [Rat.num_pow,Rat.num_intCast] at eqn
  have hq : (3:ℤ)∣q.num := (show Prime (3:ℤ) by norm_num).dvd_of_dvd_pow
    (show (3:ℤ)∣q.num^3 from ⟨3*a,by linear_combination eqn⟩)
  obtain ⟨w,hw⟩ := hq
  rw [hw] at eqn
  apply ha
  exact ⟨w^3,by nlinarith only [eqn]⟩

private theorem num_is_cube (a b : ℤ) (q : ℚ) (hb : b≠0) (hc : IsCoprime a b)
    (eqn : q^3=(a:ℚ)/b) : ∃ w : ℤ, a=w^3 := by
  rw [← Rat.divInt_eq_div] at eqn
  obtain ⟨c,ha,hb'⟩ := Rat.num_den_mk hb eqn
  have hcu := hc.isUnit_of_dvd' (show c∣a from ⟨_,ha⟩) (show c∣b from ⟨_,hb'⟩)
  simp only [Rat.num_pow] at ha
  rcases Int.isUnit_iff.mp hcu with h|h
  · exact ⟨q.num,by simpa [h] using ha⟩
  · exact ⟨-q.num,by rw [h] at ha; linear_combination ha⟩

/-- The three cube classes from the three rational dual-isogeny preimages
all fail on a nonzero primitive hard parameter. -/
public theorem no_cube_classes (u v : ℤ) (hu : u≠0) (hv : v≠0) (hc : IsCoprime u v)
    (hh : ¬(3:ℤ)∣2*u^3-v^3) (q : ℚ) :
    q^3≠((9*(4*u^3+v^3):ℤ):ℚ) ∧ q^3≠((9*(u^3+v^3):ℤ):ℚ) ∧
    q^3≠((u^3+v^3:ℤ):ℚ)/((4*u^3+v^3:ℤ):ℚ) := by
  have ha : ¬(3:ℤ)∣u^3+v^3 := by omega
  have hb : ¬(3:ℤ)∣4*u^3+v^3 := by omega
  refine ⟨no_nine hb _,no_nine ha _,?_⟩
  intro h
  have bn : 4*u^3+v^3≠0 := fun bz => hb (bz ▸ dvd_zero _)
  obtain ⟨w,hw⟩ := num_is_cube _ _ q bn (coprime_factors u v hc ha) h
  have hn : w≠0 := by intro zz; rw [zz] at hw; simp at hw; exact ha (hw ▸ dvd_zero _)
  exact (fermatLastTheoremFor_iff_int.mp fermatLastTheoremThree) u v w hu hv hn hw

#print axioms no_cube_classes
end ThreeCubesResearch.PureTraceThird
