import Dec30QCFlagMatrix

/-! Elementary reduction into the Eisenstein ring modulo three. -/
namespace ThreeCubesResearch.QC

namespace Flag
open EisensteinResidual QuadraticAlgebra

open FX.Unitary

abbrev ρ := red 3
def j (k : ℤ) : E 3 := (k:E 3)*(ρ W-star (ρ W))

theorem three_zero : (3:E 3)=0 := by decide

theorem red_star (a : Eis) : ρ (star a)=star (ρ a) := by
  obtain ⟨r,s⟩ := a
  apply QuadraticAlgebra.ext <;> simp [ρ,red,star_mk]

theorem red_norm (a : Eis) :
    (a.norm:E 3)=ρ a*star (ρ a) := by
  rw [←red_star,←map_mul,←NormGrid.norm_eis,map_intCast]

theorem norm_re {a : Eis} {m : ℤ}
    (h : ρ a*star (ρ a)=(m:E 3)) : (a.norm:ZMod 3)=(m:ZMod 3) := by
  rw [←red_norm] at h
  simpa only [re_intCast] using congrArg re h

theorem cast_norm_one {a : Eis} (h : (a.norm:ZMod 3)=1) : (a.norm:E 3)=1 := by
  apply QuadraticAlgebra.ext <;> simp [h]

theorem nz3 {x : ℤ} : (x:ZMod 3) ≠ 0 ↔ ¬3 ∣ x := by
  rw [ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num

theorem norm_beta_one {y z : ℤ} (h : ¬3 ∣ y+z) : ((beta y z).norm:ZMod 3)=1 := by
  have v : ((y+z:ℤ):ZMod 3)^2=1 :=
    (by decide : ∀ a : ZMod 3, a ≠ 0 → a^2=1) _ (nz3.mpr h)
  rw [show (beta y z).norm=(y+z)^2-3*y*z by rw [norm_formula]; unfold beta; ring]
  push_cast at *
  rw [v,show (3:ZMod 3)=0 by decide]
  ring

theorem j_sq (k : ℤ) : j k^2=0 := by
  unfold j
  rw [mul_pow,show (ρ W-star (ρ W))^2=0 by decide,mul_zero]

theorem j_star (k : ℤ) : star (j k)= -j k := by
  simp only [j,star_mul,star_intCast,star_sub,star_star]
  ring

theorem j_fix (k : ℤ) : ρ W*j k=j k := by
  unfold j
  rw [mul_left_comm,show ρ W*(ρ W-star (ρ W))=ρ W-star (ρ W) by decide]

theorem j_star_fix (k : ℤ) : star (ρ W)*j k=j k := by
  unfold j
  rw [mul_left_comm,show star (ρ W)*(ρ W-star (ρ W))=ρ W-star (ρ W) by decide]

theorem j_digits (k : ℤ) : (j k).re=(k:ZMod 3) ∧ (j k).im=2*(k:ZMod 3) := by
  rw [j,show ρ W-star (ρ W)=(⟨1,2⟩:E 3) by decide]
  simp [_root_.mul_comm]

theorem choose_k (x : ℤ) {e : ℤ} (h : ¬3 ∣ e) :
    ∃ k : ℤ, ¬3 ∣ k ∧ ¬3 ∣ x-k*e := by
  by_cases u : 3 ∣ x-e
  · exact ⟨-1,by decide,by rw [neg_one_mul]; omega⟩
  · exact ⟨1,by decide,by rw [one_mul]; exact u⟩

#print axioms choose_k
#print axioms norm_beta_one
#print axioms j_sq
#print axioms j_digits

end Flag

end ThreeCubesResearch.QC
