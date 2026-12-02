import CubicValueCRT
import Mathlib.Data.ZMod.Units

/-! Lifting a unit cubic residue to a primitive parameter pair, and then
moving through the same residue class to arbitrarily large positive values. -/
namespace ThreeCubesResearch.PrimitiveCubicValues

open CubicPath CubicValueCRT PrimeDenominatorForms

theorem unit_lift {M N : ℕ} (hN : N≠0) (hMN : M∣N) {r : ℤ} (hr : IsCoprime (M:ℤ) r) :
    ∃ t : ℤ, IsCoprime (N:ℤ) t ∧ t ≡ r [ZMOD (M:ℤ)] := by
  let : NeZero N := ⟨hN⟩
  obtain ⟨u,hu⟩ := (ZMod.coe_int_isUnit_iff_isCoprime r M).2 hr
  obtain ⟨v,hv⟩ := ZMod.unitsMap_surjective hMN u
  refine ⟨(v:ZMod N).val,(ZMod.coe_int_isUnit_iff_isCoprime ..).1 (by simp),?_⟩
  apply (ZMod.intCast_eq_intCast_iff _ _ _).1
  have hv' := congrArg (fun q : (ZMod M)ˣ => (q:ZMod M)) hv
  rw [← hu,←hv']
  change (((v:ZMod N).val:ℤ):ZMod M)=↑(ZMod.unitsMap hMN v)
  rw [ZMod.unitsMap_val,ZMod.cast_eq_val,Int.cast_natCast]

theorem lift_pair {f : Point ℤ} {N : ℕ} (hN : 1<N) {u v : ℤ}
    (hf : IsCoprime (N:ℤ) (value f u v)) :
    ∃ x y : ℤ, IsCoprime x y ∧ y≠0 ∧ x≡u [ZMOD (N:ℤ)] ∧ y≡v [ZMOD (N:ℤ)] := by
  have hg : 0<Int.gcd u v := by
    by_contra! h
    have hg0 : Int.gcd u v=0 := by omega
    obtain rfl : u=0 := by simpa [hg0] using Int.gcd_dvd_left u v
    obtain rfl : v=0 := by simpa [hg0] using Int.gcd_dvd_right 0 v
    simp [value,form,Int.isCoprime_iff_gcd_eq_one] at hf
    omega
  obtain ⟨g,x,y,_,hc,hu,hv⟩ := Int.exists_gcd_one' hg
  obtain ⟨a,b,e⟩ := Int.isCoprime_iff_gcd_eq_one.2 hc
  have hdiv : (g:ℤ)∣value f u v := by
    refine ⟨(g:ℤ)^2*value f x y,?_⟩
    rw [hu,hv]; unfold value form; ring
  obtain ⟨j,k,w⟩ := hf.of_isCoprime_of_dvd_right hdiv
  let X := u-(N:ℤ)*b
  let Y := v+(N:ℤ)*a
  have eq1 : a*X+b*Y=g := by dsimp [X,Y]; rw [hu,hv]; linear_combination (g:ℤ)*e
  have eq2 : x*Y-y*X=N := by dsimp [X,Y]; rw [hu,hv]; linear_combination (N:ℤ)*e
  have prim : IsCoprime X Y := ⟨k*a-j*y,k*b+j*x,by linear_combination w+k*eq1+j*eq2⟩
  have hx : X ≡ u [ZMOD (N:ℤ)] := Int.modEq_iff_dvd.2 ⟨b,by dsimp [X]; ring⟩
  have hy : Y ≡ v [ZMOD (N:ℤ)] := Int.modEq_iff_dvd.2 ⟨-a,by dsimp [Y]; ring⟩
  by_cases z : Y=0
  · obtain ⟨a,b,h⟩ := prim
    rw [z,mul_zero,add_zero] at h
    exact ⟨X,N,⟨a,0,by simpa using h⟩,by exact_mod_cast (by omega : N≠0),hx,
      (show (N:ℤ) ≡ 0 [ZMOD (N:ℤ)] by simp).trans (z ▸ hy)⟩
  · exact ⟨X,Y,prim,z,hx,hy⟩

private theorem large_cubic {a b c d T L : ℤ} (ha : 1≤a)
    (hT : |b|+|c|+|d|+|L|+2≤T) : L<a*T^3+b*T^2+c*T+d := by
  have hb := abs_nonneg b
  have hc := abs_nonneg c
  have hd := abs_nonneg d
  have hl := abs_nonneg L
  have ht : 1≤T := by omega
  have ht2 : T≤T^2 := by nlinarith [mul_nonneg (show 0≤T by omega) (sub_nonneg.2 ht)]
  have hb' := mul_le_mul_of_nonneg_right (neg_abs_le b) (sq_nonneg T)
  have hc' := mul_le_mul_of_nonneg_right (neg_abs_le c) (show 0≤T by omega)
  have hA := mul_le_mul_of_nonneg_right ha (show 0≤T^3 by positivity)
  have sum := mul_le_mul_of_nonneg_right hT (sq_nonneg T)
  have ac := mul_le_mul_of_nonneg_left ht2 hc
  have ad := mul_le_mul_of_nonneg_left (show 1≤T^2 by omega) hd
  have al := mul_le_mul_of_nonneg_left (show 1≤T^2 by omega) hl
  nlinarith [neg_abs_le d,le_abs_self L]

theorem large_primitive {f : Point ℤ} (ha : 0<f 0) {N : ℕ} (hN : 1<N) {r : ℤ}
    (hr : IsCoprime (N:ℤ) r) (h : Represents f r N) (L : ℤ) :
    ∃ x y : ℤ, IsCoprime x y ∧ L<value f x y ∧ (N:ℤ)∣r-value f x y := by
  obtain ⟨u,v,hv⟩ := h
  obtain ⟨x,y,hxy,hy,hx',hy'⟩ := lift_pair hN (transfer_coprime hr hv)
  let K := |f 1*y|+|f 2*y^2|+|f 3*y^3|+|L|+2+|x|
  let T := x+(N:ℤ)*|y| * K
  have hK : 0≤K := by dsimp [K]; positivity
  have hfactor : 1≤(N:ℤ)*|y| := by
    have hn : (0:ℤ)<N := by exact_mod_cast (show 0<N by omega)
    have hmul := mul_pos hn (abs_pos.mpr hy); omega
  have hT : |f 1*y|+|f 2*y^2|+|f 3*y^3|+|L|+2≤T := by
    have en := mul_le_mul_of_nonneg_right hfactor hK
    dsimp [K,T] at *; linarith [neg_abs_le x]
  have high := large_cubic (a:=f 0) (by omega) hT
  refine ⟨T,y,?_,?_,?_⟩
  · obtain ⟨b,c,he⟩ := hxy
    rcases abs_choice y with e | e
    · exact ⟨b,c-b*N*K,by dsimp only [T]; rw [e]; linear_combination he⟩
    · exact ⟨b,c+b*N*K,by dsimp only [T]; rw [e]; linear_combination he⟩
  · unfold value form; linear_combination high
  · have hTx : T ≡ x [ZMOD (N:ℤ)] := Int.modEq_iff_dvd.2 ⟨-|y| * K,by dsimp [T]; ring⟩
    exact Int.modEq_iff_dvd.1 ((CubicValueCRT.respects f (hTx.trans hx') hy').trans
      (Int.modEq_iff_dvd.2 hv))

end ThreeCubesResearch.PrimitiveCubicValues
