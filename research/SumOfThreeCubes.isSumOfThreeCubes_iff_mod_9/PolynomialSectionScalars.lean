import RescaledSectionTargets
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic

/-! On cubefree targets and their fixed cube multiples, the rational scaling
of a polynomial section of degree at least two belongs to a fixed finite set. -/
namespace ThreeCubesResearch.PolynomialSectionScalars
open Set

def Cubefree (n : ℤ) : Prop := ∀ u : ℤ, u^3∣n → IsUnit u

/-- A cubefree factor cannot enlarge a third-power divisor coming from L. -/
theorem absorb {w L n : ℤ} (hl : L≠0) (sf : Cubefree n)
    (hd : w^3∣L^3*n) : w∣L := by
  have nn : n≠0 := by
    rintro rfl
    have un := sf 0 (dvd_zero _)
    simp at un
  have nw : w≠0 := by
    rintro rfl
    simp [hl,nn] at hd
  obtain ⟨k,hk⟩ := hd
  let r := (L:ℚ)/(w:ℚ)
  have rw' : r*(w:ℚ)=L := (div_mul_cancel₀ _ (by exact_mod_cast nw))
  have rn := (div_eq_iff (by exact_mod_cast r.den_ne_zero : (r.den:ℚ)≠0)).mp r.num_div_den
  have eq : (r.num:ℤ)^3*n=(r.den:ℤ)^3*k := by
    apply (Int.cast_injective (α:=ℚ))
    push_cast
    apply mul_right_cancel₀ (pow_ne_zero 3 (by exact_mod_cast nw : (w:ℚ)≠0))
    have term : (r.num:ℚ)*(w:ℚ)=(r.den:ℚ)*(L:ℚ) := by rw [rn,←rw']; ring
    have rat_hk : (L:ℚ)^3*n=(w:ℚ)^3*k := by exact_mod_cast hk
    calc
      _ = ((r.num:ℚ)*(w:ℚ))^3*n := by ring
      _ = _ := by rw [term]; push_cast; linear_combination (r.den:ℚ)^3*rat_hk
  have cop : IsCoprime ((r.den:ℤ)^3) (r.num^3) := r.isCoprime_num_den.symm.pow_left.pow_right
  have unit := sf (r.den:ℤ) (cop.dvd_of_dvd_mul_left ⟨k,eq⟩)
  have den : r.den=1 := by
    rw [Int.isUnit_iff] at unit
    omega
  have rr : (r.num:ℚ)=r := by simpa [den] using rn
  refine ⟨r.num,?_⟩
  apply (Int.cast_injective (α:=ℚ))
  push_cast
  rw [rr,←rw',mul_comm]

/-- In degree k+2, every successful scaling s has L*s equal to an integer
dividing (L*j)^2, when the target is j^3 times a cubefree integer. -/
theorem scalar_divides {L j m h D a b : ℤ} {s : ℚ} (k : ℕ)
    (hl : L≠0) (hj : j≠0) (sf : Cubefree m)
    (eq : (L*j)^3*m=h^3*a*b^2*(D*b^(k+1))^3)
    (scale : s*(L:ℚ)=h*D*(b:ℚ)^(k+2)) :
    ∃ v : ℤ, v∣(L*j)^2 ∧ s*(L:ℚ)=(v:ℚ) := by
  let u := h*D*b^(k+1)
  have ud : u∣L*j := absorb (mul_ne_zero hl hj) sf ⟨a*b^2,by rw [eq]; dsimp [u]; ring⟩
  have bu : b∣u := ⟨h*D*b^k,by dsimp [u]; ring⟩
  refine ⟨u*b,by simpa [pow_two] using mul_dvd_mul ud (bu.trans ud),?_⟩
  rw [scale]
  dsimp [u]
  push_cast
  ring

#print axioms absorb
#print axioms scalar_divides
end ThreeCubesResearch.PolynomialSectionScalars
