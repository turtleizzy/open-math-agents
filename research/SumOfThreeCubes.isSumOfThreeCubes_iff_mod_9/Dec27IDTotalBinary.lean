import Dec27IDTotalSwitch

/-! The non-split binary cubic on the image plane, including a parametrization
of both marks and the rational boundary test. -/
namespace ThreeCubesResearch.ID.TotalDen

def levelForm {R : Type*} [CommRing R] (d s t : R) :=
  s^3-6*(d^2-1)*s^2*t+12*(d^4+1)*s*t^2-6*(d^6-1)*t^3

theorem depress {R : Type*} [CommRing R] (d s t : R) :
    levelForm d (s+2*(d^2-1)*t) t =
    s^3+24*d^2*s*t^2+2*(d^6+12*d^4-12*d^2-1)*t^3 := by
  unfold levelForm
  ring

theorem param (d s t : ℚ) (hd : d≠0) :
    let x := d^2*t-(s+t)/d
    let y := d^2*t+(s+t)/d
    let z := s-2*d^2*t
    plane d x y z ∧ x+y+z=s ∧ x^3+y^3+z^3=levelForm d s t ∧
    first d x y z=(d^3-1)*t-d*s ∧ second d x y z=d*s-(d^3+1)*t ∧
    third d x y z=s+2*t := by
  dsimp [plane,first,second,third,levelForm]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> field_simp <;> ring

theorem param_image {R : Type*} [CommRing R] (d s t : R) :
    let a := (d^3-1)*t-d*s
    let b := d*s-(d^3+1)*t
    let c := s+2*t
    a+b+c=s ∧ a^3+b^3+c^3=levelForm d s t ∧ 2*d*(a+b+c)=b-a-d^3*(a+b) := by
  dsimp [levelForm]
  exact ⟨by ring,by ring,by ring⟩

theorem zero_sum {a b c : ℚ} (h : a^3+b^3+c^3=0) : a+b+c=0 := by
  have hz : a=0 ∨ b=0 ∨ c=0 := by
    by_contra! h'
    exact (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree) a b (-c)
      h'.1 h'.2.1 (neg_ne_zero.mpr h'.2.2) (by linear_combination h)
  rcases hz with rfl|rfl|rfl
  · have e : b = -c := (show Odd 3 by decide).pow_injective (by linear_combination h)
    linear_combination e
  · have e : a = -c := (show Odd 3 by decide).pow_injective (by linear_combination h)
    linear_combination e
  · have e : a = -b := (show Odd 3 by decide).pow_injective (by linear_combination h)
    linear_combination e

theorem anisotropic {d s t : ℚ} (hd : 1 < d) (h : levelForm d s t=0) :
    s=0 ∧ t=0 := by
  obtain ⟨hs,hf,_⟩ := param_image d s t
  have h0 := hs.symm.trans (zero_sum (hf.trans h))
  refine ⟨h0,?_⟩
  subst s
  have hh : d^6-1≠0 := ne_of_gt (sub_pos.mpr (one_lt_pow₀ hd (by decide)))
  have h' : -6*(d^6-1)*t^3=0 := by unfold levelForm at h; linear_combination h
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h').resolve_left (mul_ne_zero (by norm_num) hh))

#print axioms depress
#print axioms param
#print axioms param_image
#print axioms anisotropic
end ThreeCubesResearch.ID.TotalDen
