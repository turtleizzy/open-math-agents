import Dec27FourLine

/-! The 3-adic step for all admissible unit levels, after choosing the sign. -/
namespace ThreeCubesResearch.RaySufficiency.HesseLine
open PairSumFibers

variable {n u v : ℤ}

private theorem three_cube (h : (n:ZMod 9)=1 ∨ (n:ZMod 9)= -1) :
    ∃ u : ℤ_[3], u^3=n := by
  rcases h with h|h
  · have eq : n≡1 [ZMOD 9] := (ZMod.intCast_eq_intCast_iff _ _ _).mp (by simpa using h)
    obtain ⟨k,hk⟩ := eq.symm.dvd
    exact three_lift n (1+3*k) (by omega) ⟨k^2*(1+k),by linear_combination -hk⟩
  · have eq : n≡-1 [ZMOD 9] := (ZMod.intCast_eq_intCast_iff _ _ _).mp (by simpa using h)
    obtain ⟨k,hk⟩ := eq.symm.dvd
    exact three_lift n (-1+3*k) (by omega) ⟨k^2*(-1+k),by linear_combination -hk⟩


theorem at_three (hn : (n:ZMod 9)= -1 ∨ (n:ZMod 9)=2)
    (hu : (u:ZMod 9)=n) (h : 3*v=1+u) : Has ℤ_[3] n u v := by
  rcases hn with hn | hn
  · obtain ⟨a,ha⟩ := three_cube (Or.inr hn)
    exact of_cube ha _ _
  have h9 := congrArg (Int.cast : ℤ → ZMod 9) h
  push_cast at h9
  rw [hu,hn] at h9
  have v3 : (v:ZMod 3)=1 := by
    have hd : (3*v:ℤ)≡3 [ZMOD 9] := (ZMod.intCast_eq_intCast_iff _ _ _).mp
      (by push_cast;rw [h9];decide)
    have e : v≡1 [ZMOD 3] := by unfold Int.ModEq at *;omega
    simpa using (ZMod.intCast_eq_intCast_iff _ _ _).mpr e
  have u3 : (u:ZMod 3)=2 := by
    have e := congrArg (Int.cast : ℤ → ZMod 3) h
    push_cast at e
    rw [v3] at e
    linear_combination -e

  have hr : IsUnit (B u v:ℤ_[3]) := by
    unfold B
    refine ReciprocalPlane.Turn.unit_of_res ?_
    simp only [map_mul,map_sub,map_neg,map_ofNat,map_intCast,u3,v3]
    decide
  have hm : IsUnit ((m u v:ℤ):ℤ_[3]) := by
    refine unit_cast ?_
    unfold m
    push_cast
    rw [v3,u3]
    decide
  have he : ∀ z : ZMod 9, 3*z=1+2 → -(B 2 z)^2*m 2 z*2=1 ∨
      -(B 2 z)^2*m 2 z*2= -1 := by decide
  obtain ⟨l,hl⟩ := three_cube (n:= -(B u v)^2*m u v*n) (by
    unfold B m
    push_cast
    rw [hu,hn]
    exact he _ h9)
  obtain ⟨b,hb⟩ := hr.dvd (a:=l)
  refine by_diagonal hm (x:=0) (l:=b) ?_
  apply mul_left_cancel₀ (pow_ne_zero 2 hr.ne_zero)
  rw [hb] at hl
  unfold B m at hl ⊢
  unfold A
  push_cast at hl ⊢
  linear_combination -hl

end ThreeCubesResearch.RaySufficiency.HesseLine
