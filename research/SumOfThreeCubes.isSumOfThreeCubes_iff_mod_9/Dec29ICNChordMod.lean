import Mathlib

/-! Residues at three for the conjugate-chord comparison. -/
namespace ThreeCubesResearch.ICN.Chord
set_option maxHeartbeats 850000

def U (x : ℤ) : Prop := ¬ (3:ℤ) ∣ x
def Once (x : ℤ) : Prop := ∃ k, U k ∧ x = 3*k
def F (x y z : ℤ) := x^3+y^3+z^3
def J (x y z a b c : ℤ) := x^2*a+y^2*b+z^2*c
def Q (u v : ℤ) := u^2+u*v+v^2

theorem U.mul {x y : ℤ} (hx : U x) (hy : U y) : U (x*y) :=
  fun h => ((show Prime (3:ℤ) by norm_num).dvd_mul.mp h).elim hx hy

theorem U.neg {x : ℤ} (hx : U x) : U (-x) := by simpa [U] using hx
theorem U.sq {x : ℤ} (hx : U x) : U (x^2) := by simpa [pow_two] using hx.mul hx
theorem U.cube {x : ℤ} (hx : U x) : U (x^3) := by simpa [pow_succ] using hx.sq.mul hx
theorem U.add3 {x : ℤ} (hx : U x) (t : ℤ) : U (x+3*t) := by unfold U at *; omega
theorem U.sub3 {x : ℤ} (hx : U x) (t : ℤ) : U (x-3*t) := by unfold U at *; omega
theorem Once.nine {x : ℤ} (hx : Once x) : ¬ (9:ℤ) ∣ x := by
  obtain ⟨x,h,rfl⟩ := hx
  unfold U at h
  omega

private theorem cube_mod (x : ℤ) :
    (x%3=0 ∧ x^3%9=0) ∨ (x%3=1 ∧ x^3%9=1) ∨ (x%3=2 ∧ x^3%9=8) := by
  rcases (show 3 ∣ x ∨ 3 ∣ x-1 ∨ 3 ∣ x+1 by omega) with ⟨t,ht⟩|⟨t,ht⟩|⟨t,ht⟩
  · have he : x^3=9*(3*t^3) := by rw [ht]; ring
    omega
  · have he : x^3=1+9*(t+3*t^2+3*t^3) := by rw [show x=1+3*t by omega];ring
    omega
  · have he : x^3= -1+9*(t-3*t^2+3*t^3) := by rw [show x= -1+3*t by omega];ring
    omega

theorem same_residue {x y z : ℤ} (h : Once (F x y z)) :
    x%3=y%3 ∧ x%3=z%3 ∧ U x ∧ U (y+z) := by
  have h₁ := h.nine
  obtain ⟨k,_,hk⟩ := h
  unfold F at h₁ hk
  have hx := cube_mod x
  have hy := cube_mod y
  have hz := cube_mod z
  unfold U
  omega

private theorem direction_residue {a b c : ℤ}
    (hg : 9 ∣ F a b c) (hp : U a ∨ U b ∨ U c) :
    a%3≠b%3 ∧ b%3≠c%3 ∧ c%3≠a%3 := by
  unfold F at hg
  unfold U at hp
  have ha := cube_mod a
  have hb := cube_mod b
  have hc := cube_mod c
  omega

private theorem cast3 {x : ℤ} : (x:ZMod 3)=0 ↔ 3 ∣ x :=
  ZMod.intCast_zmod_eq_zero_iff_dvd _ _

private theorem pair3 (x y : ℤ) : (x:ZMod 3)=y ↔ x%3=y%3 := by
  rw [← sub_eq_zero,← Int.cast_sub,cast3]
  omega

private theorem dots3 (x a b c : ZMod 3) :
    x ≠ 0 → a ≠ b → b ≠ c → c ≠ a →
    x^2*a+x^2*b+x^2*c = 0 ∧ a^2*x+b^2*x+c^2*x ≠ 0 := by
  revert x a b c
  decide

theorem residue_flags {x y z a b c : ℤ} (h : Once (F x y z))
    (hg : 9 ∣ F a b c) (hp : U a ∨ U b ∨ U c) :
    3 ∣ J x y z a b c ∧ U (J a b c x y z) := by
  obtain ⟨hy,hz,hx,_⟩ := same_residue h
  obtain ⟨ha,hb,hc⟩ := direction_residue hg hp
  have hh := dots3 x a b c (fun q => hx (cast3.mp q)) (mt (pair3 a b).mp ha)
    (mt (pair3 b c).mp hb) (mt (pair3 c a).mp hc)
  unfold U J
  rw [← cast3,← cast3]
  push_cast
  rw [← (pair3 _ _).mpr hy,← (pair3 _ _).mpr hz]
  exact hh

theorem norm_residue {u v : ℤ} (hq : 3 ∣ Q u v) :
    (3 ∣ u ∧ 3 ∣ v) ∨ (U u ∧ U v ∧ U (u+v) ∧ Once (Q u v)) := by
  have hu : 3 ∣ u-v := by
    have hv : 3 ∣ (u-v)^2 := by
      rw [show (u-v)^2 = Q u v-3*(u*v) by unfold Q; ring]
      exact dvd_sub hq (dvd_mul_right _ _)
    exact (show Prime (3:ℤ) by norm_num).dvd_of_dvd_pow hv
  by_cases h : 3 ∣ v
  · left;omega
  · right
    obtain ⟨t,ht⟩ := hu
    refine ⟨by unfold U;omega, h, by unfold U;omega, v^2+3*(t*v+t^2), U.add3 (U.sq h) _,?_⟩
    rw [show u=v+3*t by omega]
    unfold Q
    ring

#print axioms same_residue
#print axioms residue_flags
#print axioms norm_residue
end ThreeCubesResearch.ICN.Chord
