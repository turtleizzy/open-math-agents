import SplitPrimeFourier

/-! Fourier completion and the affine-line frequency restriction used in §2 of
Heath-Brown and Moroz (2004). The rectangle may be any finite set of integer
pairs and the modulus may be any positive integer. -/
namespace ThreeCubesResearch.HBMTranslatedFourier
open ZMod AddChar
open scoped BigOperators
variable {q : ℕ} [NeZero q]
abbrev Plane (q : ℕ) := ZMod q × ZMod q

def dot (a u : Plane q) : ZMod q := a.1*u.1+a.2*u.2

noncomputable def localSum (s : Finset (Plane q)) (a : Plane q) : ℂ :=
  ∑ u ∈ s, stdAddChar (dot a u)

theorem plane_orthogonality (u : Plane q) :
    (∑ a : Plane q, stdAddChar (dot a u)) = if u=0 then (q:ℂ)^2 else 0 := by
  obtain ⟨x,y⟩ := u
  simp only [dot,Fintype.sum_prod_type,map_add_eq_mul,← Finset.mul_sum,← Finset.sum_mul,
    SplitPrimeFourier.orth]
  by_cases hx : x=0 <;> by_cases hy : y=0 <;> simp [hx,hy,Prod.ext_iff,pow_two]

theorem local_inversion (s : Finset (Plane q)) (v : Plane q) :
    (∑ a : Plane q, localSum s a*stdAddChar (-dot a v)) =
      if v∈s then (q:ℂ)^2 else 0 := by
  have term (a u : Plane q) : stdAddChar (dot a u)*stdAddChar (-dot a v)=
      stdAddChar (dot a (u-v)) := by
    rw [←map_add_eq_mul]
    congr 1
    dsimp [dot]
    ring
  simp only [localSum,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [term,plane_orthogonality,sub_eq_zero]
  simp

def reducePair (q : ℕ) (u : ℤ×ℤ) : Plane q := (u.1,u.2)

noncomputable def boxSum (box : Finset (ℤ×ℤ)) (a : Plane q) : ℂ :=
  ∑ u ∈ box, stdAddChar (-dot a (reducePair q u))

/-- Equation (2.2), in a division-free form that also covers modulus one. -/
theorem completion (s : Finset (Plane q)) (box : Finset (ℤ×ℤ)) :
    (∑ a : Plane q, localSum s a*boxSum box a) =
      (q:ℂ)^2*(box.filter (fun u => reducePair q u ∈ s)).card := by
  simp only [boxSum,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [local_inversion]
  rw [←Finset.sum_filter]
  simp [mul_comm]

/-- The exact Fourier coefficient of a translated line. Translation contributes
a phase. Only characters annihilating the direction survive. -/
theorem translated_line (u v b c m n : ZMod q) :
    (∑ t : ZMod q, stdAddChar (m*(u*t+b)+n*(v*t+c))) =
      if m*u+n*v=0 then (q:ℂ)*stdAddChar (m*b+n*c) else 0 := by
  have ex (t : ZMod q) : m*(u*t+b)+n*(v*t+c)=t*(m*u+n*v)+(m*b+n*c) := by ring
  simp_rw [ex,map_add_eq_mul]
  rw [←Finset.sum_mul,SplitPrimeFourier.orth]
  split_ifs <;> simp

theorem norm_translated_line (u v b c m n : ZMod q) :
    ‖∑ t : ZMod q, stdAddChar (m*(u*t+b)+n*(v*t+c))‖ =
      if m*u+n*v=0 then (q:ℝ) else 0 := by
  rw [translated_line]
  split_ifs <;> simp [stdAddChar_apply,Circle.norm_coe]

#print axioms completion
#print axioms norm_translated_line
end ThreeCubesResearch.HBMTranslatedFourier
