import Dec30QCIncPrimitive

/-! The third and centered coordinate equations force h to be integral at hard levels. -/
namespace ThreeCubesResearch.QC

namespace Center

def Hard (n : ℤ) : Prop :=
  n%9=2 ∨ n%9=3 ∨ n%9=6 ∨ n%9=7

private theorem cube_residue (u : ℤ) :
    u^3%9=0 ∨ u^3%9=1 ∨ u^3%9=8 := by
  have h₀ : ∀ x : Fin 9, (x.val:ℤ)^3%9=0 ∨ (x.val:ℤ)^3%9=1 ∨ (x.val:ℤ)^3%9=8 :=
    by decide
  have h := h₀ ⟨(u%9).toNat,by omega⟩
  dsimp only at h
  have hu : u%9 ≡ u [ZMOD 9] := Int.emod_emod _ _
  have hw : (u%9)^3%9=u^3%9 := hu.pow 3
  rw [Int.toNat_of_nonneg (by omega),hw] at h
  exact h

theorem pair_nonzero {n s y u : ℤ} (hn : Hard n)
    (he : n=s*(s^2-3*s*y+3*y^2)+u^3) : ¬3 ∣ s := by
  rintro ⟨w,rfl⟩
  have h₀ : n=u^3+9*(w*(3*w^2-3*w*y+y^2)) := by rw [he];ring
  have h := cube_residue u
  unfold Hard at hn
  omega

private theorem int_of_sq {m : ℤ} {w : ℚ} (h : w^2=m) :
    ∃ k : ℤ, w=k := by
  have hs : IsSquare m := Rat.isSquare_intCast_iff.mp
    ((isSquare_iff_exists_sq _).mpr ⟨w,h.symm⟩)
  obtain ⟨k,rfl⟩ := (isSquare_iff_exists_sq _).mp hs
  rw [Int.cast_pow] at h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
  · exact ⟨k,h⟩
  · exact ⟨-k,by rw [Int.cast_neg,h]⟩

variable {n p q s y u : ℤ} {h : ℚ}

theorem three_shift
    (he : (q:ℚ)^3=n+p*(2*(p:ℚ)^2+3*h))
    (hy : 3*(q:ℚ)^3*y=p*(3*(p:ℚ)^2+4*h)*s-3*(p:ℚ)*n+h*(2*(p:ℚ)^2+3*h)) :
    ∃ w : ℤ, 3*h=w := by
  let a := q^3-n-2*p^3
  apply int_of_sq (m:=9*q^3*y-9*p^3*s-4*a*s+9*p*n-2*p*a)
  unfold a
  push_cast
  linear_combination -3*hy+(4*(s:ℚ)+2*p)*he

theorem integer_shift (hs : ¬3 ∣ s)
    (he : (q:ℚ)^3=n+p*(2*(p:ℚ)^2+3*h))
    (hu : (q:ℚ)^2*u=n-((p:ℚ)^2+h)*s)
    (hy : 3*(q:ℚ)^3*y=p*(3*(p:ℚ)^2+4*h)*s-3*(p:ℚ)*n+h*(2*(p:ℚ)^2+3*h)) :
    ∃ w : ℤ, h=w := by
  obtain ⟨a,ha⟩ := three_shift he hy
  obtain ⟨b,c,hc⟩ := Int.prime_three.coprime_iff_not_dvd.mpr hs
  have hc' : (b:ℚ)*3+c*(s:ℚ)=1 := by exact_mod_cast hc
  refine ⟨b*a+c*(n-q^2*u-p^2*s),?_⟩
  push_cast
  linear_combination (b:ℚ)*ha+(c:ℚ)*hu-h*hc'

#print axioms pair_nonzero
#print axioms integer_shift

end Center

end ThreeCubesResearch.QC
