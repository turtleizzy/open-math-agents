import Dec26Image63Half

/-! For residuals in the 7 mod 9 family the tangent obstruction
at three is both necessary and sufficient for a denominator prime. -/

namespace ThreeCubesResearch.StrictThree
open LocalHalf

private theorem tangent_table : ∀ a b d : ZMod 9, a^3+b^3 = 7*d^3 →
    (a=1 ∨ b=1 ∨ d=1) →
    (d*(a^3-b^3)=0 ∧ a*(a^3+2*b^3)≠0) ∨
    (3*(d*(a^3-b^3))=0 ∧ 3*(a*(a^3+2*b^3))≠0) := by
  decide

private theorem table_apply {a b d x : ZMod 9} (e : a^3+b^3 = 7*d^3)
    (h : a=1 ∨ b=1 ∨ d=1) (eq : x*d*(a^3-b^3) = a*(a^3+2*b^3)) : False := by
  rw [mul_assoc x] at eq
  rcases tangent_table a b d e h with ⟨s,t⟩|⟨s,t⟩
  · exact t (by rw [← eq,s,mul_zero])
  · exact t (by rw [← eq,mul_left_comm,s,mul_zero])

theorem tangent_forces_pole {D : ℤ} (hd : D%9=7)
    {x y : ℚ_[3]} (h : Tangent (D:ℚ_[3]) x y) : 1 < ‖x‖ := by
  classical
  obtain ⟨a,b,e,_,eq,_⟩ := h
  by_contra! ht
  let X : ℤ_[3] := ⟨x,ht⟩
  let s : Finset ℚ_[3] := {a,b,1}
  obtain ⟨m,hm,hmax⟩ := s.exists_max_image (fun x => ‖x‖) ⟨1, by simp [s]⟩
  have ha : ‖a‖ ≤ ‖m‖ := hmax a (by simp [s])
  have hb : ‖b‖ ≤ ‖m‖ := hmax b (by simp [s])
  have hc : ‖(1:ℚ_[3])‖ ≤ ‖m‖ := hmax 1 (by simp [s])
  have hn : m≠0 := by intro he; norm_num [he] at hc
  let A : ℤ_[3] := ⟨a/m, by rw [norm_div]; exact div_le_one_of_le₀ ha (norm_nonneg _)⟩
  let B : ℤ_[3] := ⟨b/m, by rw [norm_div]; exact div_le_one_of_le₀ hb (norm_nonneg _)⟩
  let d : ℤ_[3] := ⟨1/m, by rw [norm_div]; exact div_le_one_of_le₀ hc (norm_nonneg _)⟩
  have he : A^3+B^3=D*d^3 := by
    apply PadicInt.ext
    change (a/m)^3+(b/m)^3=(D:ℚ_[3])*(1/m)^3
    field_simp
    exact e
  have heq : X*d*(A^3-B^3) = A*(A^3+2*B^3) := by
    apply PadicInt.ext
    change x*(1/m)*((a/m)^3-(b/m)^3) = (a/m)*((a/m)^3+2*(b/m)^3)
    field_simp
    simpa only [mul_comm (2:ℚ_[3])] using eq
  have hu : A=1 ∨ B=1 ∨ d=1 := by
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with ma|mb|me
    · left; apply PadicInt.ext
      change a/m=1
      exact (congrArg (· / m) ma.symm).trans (div_self hn)
    · right; left; apply PadicInt.ext
      change b/m=1
      exact (congrArg (· / m) mb.symm).trans (div_self hn)
    · right; right; apply PadicInt.ext
      change 1/m=1
      exact (congrArg (· / m) me.symm).trans (div_self hn)
  let f : ℤ_[3] →+* ZMod 9 := PadicInt.toZModPow 2
  have h₁ := congrArg f he
  have h₂ := congrArg f heq
  have r : (D:ZMod 9)=7 := by
    rw [show (7:ZMod 9)=((7:ℤ):ZMod 9) by norm_num, ZMod.intCast_eq_intCast_iff]
    exact show D % 9 = 7 % 9 by simpa using hd
  simp only [map_add, map_intCast, map_mul, map_pow, r] at h₁
  simp only [map_add, map_sub, map_ofNat, map_mul, map_pow] at h₂
  apply table_apply h₁ _ h₂
  rcases hu with h|h|h <;> simp [h]

theorem tangent_iff {D : ℤ} (hd : D%9=7) {x y : ℚ} (e : x^3+y^3=D) :
    Tangent (D:ℚ_[3]) (x:ℚ_[3]) (y:ℚ_[3]) ↔ 3∣x.den := by
  refine ⟨fun h => ?_,fun hx => local_half (q:=3) e hx (by norm_num)⟩
  by_contra hc
  exact (not_lt.mpr (Padic.norm_rat_le_one hc)) (tangent_forces_pole hd h)

end ThreeCubesResearch.StrictThree
