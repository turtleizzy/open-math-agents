import Dec26RemNine

/-! Exact exceptional levels for integral interpolation of a primitive
triple. Every root of an integral chart gives an actual triple. -/
namespace ThreeCubesResearch.CuspRem
open Polynomial

variable {n x y z s : ℤ} {D Z R : ℤ[X]}

theorem of_chart (hc : Chart n D Z R) (hd : D.eval (x+y)=x-y) (hz : Z.eval (x+y)=z) :
    Interpolates (4*(n:ℚ)) ((x+y:ℤ):ℚ) ((x-y:ℤ):ℚ) z
      (D.map (Int.castRingHom ℚ)) (Z.map (Int.castRingHom ℚ)) := by
  let f := Int.castRingHom ℚ
  obtain ⟨hD,hZ,_,_,he⟩ := hc
  refine ⟨natDegree_map_le.trans hD,natDegree_map_le.trans hZ,?_,?_,?_⟩
  · have hm := Polynomial.map_dvd f (show X^3-C (4*n) ∣ 3*X*D^2+4*Z^3 from ⟨_,he⟩)
    simpa [Polynomial.map_ofNat,map_ofNat,f] using hm
  · change (D.map f).eval (f (x+y))=f (x-y)
    rw [eval_map_apply,hd]
  · change (Z.map f).eval (f (x+y))=f z
    rw [eval_map_apply,hz]

theorem no_integral (h : 3∣n) (hh : ¬9∣n) (e : n=x^3+y^3+z^3)
    (hc : Chart n D Z R) (hd : D.eval (x+y)=x-y) (hz : Z.eval (x+y)=z) : False := by
  have hi := of_chart hc hd hz
  have hv := denominator h hh e hi
  rw [coeff_map] at hv
  simp at hv

theorem complete (e : n=x^3+y^3+z^3) (hc : IsCoprime ((x+y)^3-4*n) (2*z))
    (h : 3∣n → 9∣n) :
    ∃ D Z R, Chart n D Z R ∧ D.eval (x+y)=x-y ∧ Z.eval (x+y)=z ∧ R.eval (x+y)=0 := by
  let F := (x+y)^3-4*n
  have ht : F+3*(x+y)*(x-y)^2+4*z^3=0 := by unfold F; linear_combination -4*e
  obtain ⟨v,k,w,hv,hz,hd⟩ := CuspIndex.from_coprime hc ht
  have hgood := good hv
  have ha : ∃ D Z R, Chart n D Z R ∧ D.eval (x+y)=x-y ∧ Z.eval (x+y)=z := by
    by_cases h3 : 3∣n
    · obtain ⟨j,hj⟩ := h h3
      exact nine_from hj rfl hgood hz hd
    obtain ⟨L,hL⟩ := UnitLevel.choose_L h3
    obtain ⟨u,b,c,q,hp,hq⟩ := UnitLevel.correction h3 hL rfl hgood hz hd
    exact UnitLevel.make_chart hL hp hq
  obtain ⟨D,Z,R,hc',hD,hZ⟩ := ha
  refine ⟨D,Z,R,hc',hD,hZ,?_⟩
  have hn : F≠0 := by
    change IsCoprime F (2*z) at hc
    obtain ⟨a,b,hab⟩ := hc
    intro h0
    rw [h0] at hab
    have hv : (2:ℤ)∣1 := ⟨b*z,by linear_combination -hab⟩
    norm_num at hv
  have hr := congrArg (fun p : ℤ[X] => p.eval (x+y)) hc'.2.2.2.2
  simp only [eval_add,eval_sub,eval_X,eval_C,eval_mul,eval_pow,eval_ofNat,eval_one,hD,hZ] at hr
  apply mul_left_cancel₀ hn
  unfold F at ht ⊢
  linear_combination ht-hr

theorem classification (e : n=x^3+y^3+z^3)
    (hc : IsCoprime ((x+y)^3-4*n) (2*z)) :
    (∃ D Z R, Chart n D Z R ∧ D.eval (x+y)=x-y ∧ Z.eval (x+y)=z ∧ R.eval (x+y)=0) ↔
      (3∣n → 9∣n) := by
  refine ⟨?_,complete e hc⟩
  rintro ⟨D,Z,R,h,a,b,_⟩ hh
  by_contra hn
  exact no_integral hh hn e h a b

theorem exact_leading (e : n=x^3+y^3+z^3)
    (hc : IsCoprime ((x+y)^3-4*n) (2*z)) :
    ∃ A B : ℚ[X], Interpolates (4*(n:ℚ)) ((x+y:ℤ):ℚ) ((x-y:ℤ):ℚ) z A B ∧
      (A.coeff 3).den=(if 3∣n ∧ ¬9∣n then 3 else 1) := by
  by_cases h : 3∣n ∧ ¬9∣n
  · obtain ⟨A,B,_,_,hi,_,_,he⟩ := optimal h.1 h.2 e hc
    exact ⟨A,B,hi,by rw [if_pos h,he]⟩
  obtain ⟨D,Z,R,ha,hd,hz,_⟩ := complete e hc (by tauto)
  exact ⟨_,_,of_chart ha hd hz,by simp [h,coeff_map]⟩

#print axioms no_integral
#print axioms complete
#print axioms classification
#print axioms exact_leading

end ThreeCubesResearch.CuspRem
