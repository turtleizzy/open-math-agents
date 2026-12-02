import TangentLifts

/-! Simultaneous control of the tangent parametrization at 2 and 3. The
chosen integral direction has a nonzero sum of cubes modulo 4 and modulo
9. If its sum of cubes is even, its quadratic polar is even as well. -/

namespace ThreeCubesResearch.SmallTangentDirections

open CubicPath TangentPencil TangentLifts

private theorem two (n : ℤ) (P : Point ℤ) :
    ∃ U : Point ℤ, U 3=0 ∧ 4 ∣ mix n P U ∧ ¬4 ∣ surface n U ∧
      (2 ∣ surface n U → 2 ∣ mix n U P) := by
  have sq {a : ℤ} (h : 2 ∣ a) : 4 ∣ a^2 := by
    obtain ⟨k,rfl⟩ := h
    exact ⟨k^2,by ring⟩
  by_cases ha : 2 ∣ P 0
  · exact ⟨![1,0,0,0],rfl,by simpa [mix] using sq ha,by simp [surface],by simp [surface]⟩
  by_cases hb : 2 ∣ P 1
  · exact ⟨![0,1,0,0],rfl,by simpa [mix] using sq hb,by simp [surface],by simp [surface]⟩
  by_cases hc : 2 ∣ P 2
  · exact ⟨![0,0,1,0],rfl,by simpa [mix] using sq hc,by simp [surface],by simp [surface]⟩
  have mod4 {a : ℤ} (h : ¬2 ∣ a) : (a:ZMod 4)^2=1 := by
    have h0 : a=2*(a/2)+1 := by omega
    have t : ∀ x : ZMod 4, (2*x+1)^2=1 := by decide
    calc (a:ZMod 4)^2 = (((2*(a/2)+1:ℤ):ZMod 4))^2 := congrArg (fun z : ℤ => (z:ZMod 4)^2) h0
         _ = _ := by simpa using t ((a/2:ℤ):ZMod 4)
  refine ⟨![1,1,-2,0],rfl,?_,by simp [surface],?_⟩
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).1
    simp [mix,mod4 ha,mod4 hb,mod4 hc]
    norm_num
  · intro _
    simp [mix]
    omega

private theorem three (n : ℤ) (P : Point ℤ) :
    ∃ U : Point ℤ, U 3=0 ∧ 3 ∣ mix n P U ∧ ¬9 ∣ surface n U := by
  by_cases ha : 3 ∣ P 0
  · exact ⟨![1,0,0,0],rfl,by simpa [mix] using dvd_pow ha (by decide : 2≠0),by simp [surface]⟩
  by_cases hb : 3 ∣ P 1
  · exact ⟨![0,1,0,0],rfl,by simpa [mix] using dvd_pow hb (by decide : 2≠0),by simp [surface]⟩
  by_cases hc : 3 ∣ P 2
  · exact ⟨![0,0,1,0],rfl,by simpa [mix] using dvd_pow hc (by decide : 2≠0),by simp [surface]⟩
  have mod3 {a : ℤ} (h : ¬3 ∣ a) : (a:ZMod 3)^2=1 := by
    have t : ∀ x : ZMod 3, x≠0 → x^2=1 := by decide
    exact t _ (fun hz => h ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 hz))
  refine ⟨![1,1,1,0],rfl,?_,by simp [surface]⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1
  simp [mix,mod3 ha,mod3 hb,mod3 hc]
  decide

private theorem cubes {x y : ℤ} (h : x≡y [ZMOD 3]) : x^3≡y^3 [ZMOD 9] := by
  obtain ⟨k,hk⟩ := h.dvd
  have hy : y=x+3*k := by omega
  apply Int.modEq_of_dvd
  exact ⟨k*x^2+3*k^2*x+3*k^3,by rw [hy]; ring⟩

theorem choose (n : ℤ) (P S : Point ℤ) (hs : mix n P S=1) (hs3 : S 3=0) :
    ∃ U : Point ℤ, mix n P U=0 ∧ U 3=0 ∧ ¬4 ∣ surface n U ∧ ¬9 ∣ surface n U ∧
      (2 ∣ surface n U → 2 ∣ mix n U P) := by
  obtain ⟨A,ha3,ha,haF,haG⟩ := two n P
  obtain ⟨B,hb3,hb,hbF⟩ := three n P
  let W := lin 9 4 A B
  let U := retract n P S W
  have w4 : reduce 4 W=reduce 4 A := by
    funext i
    simp [reduce,W,lin,show (9:ZMod 4)=1 by decide,show (4:ZMod 4)=0 by decide]
  have w3 : reduce 3 W=reduce 3 B := by
    funext i
    simp [reduce,W,lin,show (9:ZMod 3)=0 by decide,show (4:ZMod 3)=1 by decide]
  have u4 : reduce 4 U=reduce 4 A := by
    apply (reduce_retract 4 n P S W ?_).trans w4
    rw [w4,← reduce_mix]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).2 ha
  have u3 : reduce 3 U=reduce 3 B := by
    apply (reduce_retract 3 n P S W ?_).trans w3
    rw [w3,← reduce_mix]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 hb
  have co4 (i : Fin 4) : U i ≡ A i [ZMOD 4] :=
    (ZMod.intCast_eq_intCast_iff _ _ 4).1 (congrFun u4 i)
  have co9 (i : Fin 4) : U i^3 ≡ B i^3 [ZMOD 9] :=
    cubes ((ZMod.intCast_eq_intCast_iff _ _ 3).1 (congrFun u3 i))
  have f4 : surface n U ≡ surface n A [ZMOD 4] :=
    ((((co4 0).pow 3).add ((co4 1).pow 3)).add ((co4 2).pow 3)).sub (((co4 3).pow 3).mul_left n)
  have f9 : surface n U ≡ surface n B [ZMOD 9] :=
    (((co9 0).add (co9 1)).add (co9 2)).sub ((co9 3).mul_left n)
  have g4 : mix n U P ≡ mix n A P [ZMOD 4] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ 4).1
    rw [reduce_mix,reduce_mix,u4]
  exact ⟨U,retract_mem hs W,by simp [U,retract,W,lin,ha3,hb3,hs3],
    fun h => haF (f4.dvd_iff.mp h),fun h => hbF (f9.dvd_iff.mp h),
    fun h => (g4.of_dvd (by decide : (2:ℤ) ∣ 4)).dvd_iff.mpr
      (haG ((f4.of_dvd (by decide : (2:ℤ) ∣ 4)).dvd_iff.mp h))⟩

end ThreeCubesResearch.SmallTangentDirections
