import Dec27TwoNormData

/-! An all-integer test and its necessity for any noncube. -/

namespace ThreeCubesResearch.TwoNorm
open SumOfThreeCubes

variable {n a : ℤ} {e : ℕ} {k : ℚ}

def fiber (n e : ℤ) := {a : ℤ | ∃ p q r w : ℤ, Data n e a p q r w}

theorem to_fiber (he : 0 < e) (hk : plane n k) (hd : k.den ∣ e) :
    ∃ a ∈ fiber n e, 1-(a:ℚ)/e=k := by
  obtain ⟨m,hm⟩ := hd
  let a := (e:ℤ)-k.num*m
  have he' : (e:ℚ) ≠ 0 := by positivity
  have heq : k*(e:ℚ)=(k.num:ℚ)*m := by
    rw [hm,Nat.cast_mul,←mul_assoc,Rat.mul_den_eq_num]
  have ha : (a:ℚ)/e=1-k := by
    rw [div_eq_iff he']
    unfold a
    push_cast
    linear_combination heq
  obtain ⟨hk,p,q,r,w,U,B,hI,hN⟩ := hk
  refine ⟨a,⟨p,q,r,w,?_⟩,by rw [ha,sub_sub_cancel]⟩
  apply (data_iff (by positivity)).mpr
  rw [Int.cast_natCast,ha]
  refine ⟨?_,U,B,hI,hN⟩
  intro h
  rw [h,Int.cast_zero,zero_div] at ha
  exact hk (sub_eq_zero.mp ha.symm).symm

theorem infinite_fiber (hnc : ∀ u : ℤ, u^3 ≠ n) :
    IsSumOfThreeCubes n ↔
      ∃ E : ℤ, 0 < E ∧ E ∣ n ∧ E^3 ≤ |n| ∧ (fiber n E).Infinite := by
  constructor
  · intro h
    obtain ⟨e,he,hd,hb,hi⟩ := (infinite_planes hnc).mp h
    refine ⟨e,by exact_mod_cast he,Int.natCast_dvd.mpr hd,?_,?_⟩
    · rw [←Int.natCast_natAbs]
      exact_mod_cast hb
    intro hf
    apply hi
    apply (hf.image (fun a : ℤ => 1-(a:ℚ)/e)).subset
    rintro k ⟨hk,hden⟩
    exact to_fiber he hk hden
  · rintro ⟨E,_,_,_,hi⟩
    obtain ⟨a,p,q,r,w,h⟩ := hi.nonempty
    exact h.solution

theorem criterion (hnc : ∀ u : ℤ, u^3 ≠ n) :
    IsSumOfThreeCubes n ↔ ∃ e a p q r w : ℤ,
      0 < e ∧ e ∣ n ∧ e^3 ≤ |n| ∧ Data n e a p q r w := by
  constructor
  · intro h
    obtain ⟨e,he,hd,hb,hi⟩ := (infinite_fiber hnc).mp h
    obtain ⟨a,p,q,r,w,h⟩ := hi.nonempty
    exact ⟨e,a,p,q,r,w,he,hd,hb,h⟩
  · rintro ⟨e,a,p,q,r,w,_,_,_,h⟩
    exact h.solution

#print axioms infinite_fiber
#print axioms criterion

end ThreeCubesResearch.TwoNorm
