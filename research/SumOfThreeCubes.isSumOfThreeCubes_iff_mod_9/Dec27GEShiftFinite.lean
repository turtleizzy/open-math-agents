import Dec27GEShiftCubic

/-! Smooth points on every signed trace plane with unit constant over p≥5. -/
namespace ThreeCubesResearch.GURec.State.Shift
open Polynomial

variable {p : ℕ} [Fact p.Prime]

private theorem choose {n y z : ZMod p}
    (eq : (1+y+z)^3+y^3+z^3=n) (ne : y^2≠z^2) :
    ∃ y z : ZMod p, (1+y+z)^3+y^3+z^3=n ∧ (1+y+z)^2+y^2≠0 := by
  by_cases h : (1+y+z)^2+y^2=0
  · refine ⟨z,y,by linear_combination eq,?_⟩
    intro g
    exact ne (by linear_combination h-g)
  exact ⟨y,z,eq,h⟩

private theorem large (hp : 17≤p) (n : ZMod p) :
    ∃ y z : ZMod p, (1+y+z)^3+y^3+z^3=n ∧ (1+y+z)^2+y^2≠0 := by
  by_cases h : n=1
  · exact ⟨0,0,by simp [h],by simp⟩
  have nz (a : ℕ) (ha : 0<a) (lt : a<p) : (a:ZMod p)≠0 :=
    fun e => Nat.not_dvd_of_pos_of_lt ha lt ((ZMod.natCast_eq_zero_iff a p).mp e)
  have n6 : (6:ZMod p)≠0 := by simpa using nz 6 (by omega) (by omega)
  have n12 : (12:ZMod p)≠0 := by simpa using nz 12 (by omega) (by omega)
  let A := 12*(n-1)
  let f : (ZMod p)[X] := C A*X^3-(C 36*X^2+C 36*X+C 15)
  have df : f.natDegree=3 := by
    have a : A≠0 := mul_ne_zero n12 (sub_ne_zero.mpr h)
    unfold f
    rw [natDegree_sub_eq_left_of_natDegree_lt,natDegree_C_mul_X_pow 3 _ a]
    rw [natDegree_C_mul_X_pow 3 _ a]
    exact (natDegree_add_le _ _).trans_lt (max_lt
      ((natDegree_add_le _ _).trans_lt (max_lt
        ((natDegree_C_mul_X_pow_le _ 2).trans_lt (by decide))
        ((natDegree_C_mul_le ..).trans_lt (by rw [natDegree_X]; decide))))
      (by rw [natDegree_C]; decide))
  obtain ⟨t,w,ut,uw,e⟩ := nonzero_square hp f df
  simp only [f,A,eval_sub,eval_add,eval_mul,eval_pow,eval_X,eval_C] at e
  let d := 6*t
  have dn : d≠0 := mul_ne_zero n6 ut
  let y := (3+w)/d
  let z := (3-w)/d
  have ey : d*y=3+w := mul_div_cancel₀ _ dn
  have ez : d*z=3-w := mul_div_cancel₀ _ dn
  apply choose (y:=y) (z:=z)
  · apply mul_left_cancel₀ (pow_ne_zero 3 dn)
    rw [mul_add,mul_add,←mul_pow,←mul_pow,←mul_pow,mul_add,mul_add,mul_one,ey,ez]
    unfold d
    linear_combination -18*e
  · intro eq
    have b := congrArg (fun x => d^2*x) eq
    rw [←mul_pow,←mul_pow,ey,ez] at b
    exact mul_ne_zero n12 uw (by linear_combination b)

private def Covers (q : ℕ) : Prop :=
  ∀ n : ZMod q, ∃ y z : ZMod q, (1+y+z)^3+y^3+z^3=n ∧ (1+y+z)^2+y^2≠0

private theorem small (hp : 5≤p) (lt : p<17) : Covers p := by
  have pp : p.Prime := Fact.out
  have c : p=5 ∨ p=7 ∨ p=11 ∨ p=13 := by
    interval_cases p <;> norm_num at pp <;> omega
  rcases c with rfl|rfl|rfl|rfl <;> unfold Covers <;> decide

theorem plane (hp : 5≤p) (n u : ZMod p) (hu : u≠0) :
    ∃ y z : ZMod p, (u+y+z)^3+y^3+z^3=n ∧ (u+y+z)^2+y^2≠0 := by
  let m := n/u^3
  have hn : u^3*m=n := mul_div_cancel₀ _ (pow_ne_zero 3 hu)
  have h : ∃ y z : ZMod p, (1+y+z)^3+y^3+z^3=m ∧ (1+y+z)^2+y^2≠0 := by
    rcases lt_or_ge p 17 with h|h
    · exact small hp h m
    exact large h m
  obtain ⟨y,z,e,k⟩ := h
  refine ⟨u*y,u*z,?_,?_⟩
  · linear_combination u^3*e+hn
  · intro v
    exact mul_ne_zero (pow_ne_zero 2 hu) k (by linear_combination v)

#print axioms plane
end ThreeCubesResearch.GURec.State.Shift
