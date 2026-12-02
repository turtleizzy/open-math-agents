import CubicGapChange

/-! Construct a nonsplit indefinite polar conic through a prescribed starting
pair, preserving the primitivity and denominator coprimality conditions. -/
namespace ThreeCubesResearch.CubicGapSeeds

open CubicGapInitial CubicGapChange CubicGapOrbit CubicGapReturn CubicGapDirections
open PrimeDenominatorForms

structure Prepared (a b c d M : ℤ) where
  u : ℤ
  v : ℤ
  s : ℤ
  t : ℤ
  mid_nonzero : u≠0 ∨ v≠0
  pair : PrimitivePair a b c d u v s t
  plus_unit : IsCoprime M (form a b c d (u+s) (v+t))
  minus_unit : IsCoprime M (form a b c d (u-s) (v-t))
  positive : 0<hessian a b c d s t
  nonsquare : ¬IsSquare (hessian a b c d s t)
  content : polar a b c d s t u v-3*form a b c d s t≠0
  gap : polar a b c d s t u v+form a b c d s t≠0

private theorem nonzero_pair {x y : ℤ} (h : IsCoprime x y) : x≠0 ∨ y≠0 := by
  by_contra! bad
  obtain ⟨rfl,rfl⟩ := bad
  obtain ⟨r,s,eqn⟩ := h
  norm_num at eqn

private theorem add_linear (A B C D E G k : ℤ) :
    E+k*G+form A B C D k 1=form A B (C+G) (D+E) k 1 := by unfold form; ring

private theorem sub_triple (A B C D E G k : ℤ) :
    E+k*G-3*form A B C D k 1=form (-3*A) (-3*B) (G-3*C) (E-3*D) k 1 := by unfold form; ring

theorem prepare {a b c d M : ℤ} (nf : Nonvanishing a b c d)
    (hd : BinaryCubicValues.discriminant a b c d≠0) (hM : 0<M) (p : Initial a b c d M) :
    Nonempty (Prepared a b c d M) := by
  let X := p.u+p.s
  let Y := p.v+p.t
  let Z := p.u-p.s
  let W := p.v-p.t
  let S : Fin 3 → ℤ := ![X,Z,p.s]
  let T : Fin 3 → ℤ := ![Y,W,p.t]
  have nz (j : Fin 3) : S j≠0 ∨ T j≠0 := by
    fin_cases j
    · exact nonzero_pair p.pair.1
    · exact nonzero_pair p.pair.2.1
    · exact p.shift_nonzero
  obtain ⟨i,j,h,hn,hs,off⟩ := square_ray nf hd S T nz
  let U := X*j-Y*i
  let V := Z*j-W*i
  have un : U≠0 := off 0
  have vn : V≠0 := off 1
  have ind : i*p.t-j*p.s≠0 := by
    intro e
    apply off 2
    change p.s*j-p.t*i=0
    linear_combination -e
  have discr : 4*(b^2-3*a*c)*(c^2-3*b*d)-(b*c-9*a*d)^2≠0 := by
    have he : 4*(b^2-3*a*c)*(c^2-3*b*d)-(b*c-9*a*d)^2=3*BinaryCubicValues.discriminant a b c d := by
      dsimp [BinaryCubicValues.discriminant]; ring
    rw [he]; exact mul_ne_zero (by decide) hd
  obtain ⟨N₀,after₀⟩ := nonsquare_perturbation hn hs discr ind
  let f := form a b c d
  let A := f i j
  let B := polar a b c d p.s p.t i j
  let C := polar a b c d i j p.s p.t
  let D := f p.s p.t
  let E := polar a b c d p.s p.t p.u p.v
  let G := polar a b c d i j p.u p.v
  have an : A≠0 := nf i j (by by_contra! hh; obtain ⟨rfl,rfl⟩ := hh; simp [U] at un)
  obtain ⟨N₁,after₁⟩ := eventually_nonzero (b:=B) (c:=C+G) (d:=D+E) an
  obtain ⟨N₂,after₂⟩ := eventually_nonzero (b:= -3*B) (c:=G-3*C) (d:=E-3*D)
    (mul_ne_zero (by decide : (-3:ℤ)≠0) an)
  obtain ⟨R,rpos,bound⟩ := CubicGapChange.common_bound nf un p.values_not_opposite
  let L := M*U^2*V^2*(R:ℤ)
  have lp : 0<L := mul_pos (mul_pos (mul_pos hM (sq_pos_of_ne_zero un))
    (sq_pos_of_ne_zero vn)) (by exact_mod_cast rpos)
  let n := |N₀|+|N₁|+|N₂|+1
  let k := L*n
  have np : 0≤n := by dsimp [n]; positivity
  have nk : n≤k := by dsimp [k]; nlinarith [mul_le_mul_of_nonneg_right (show 1≤L by omega) np]
  have lk₀ : N₀≤k := by dsimp [n] at nk; linarith [le_abs_self N₀,abs_nonneg N₁,abs_nonneg N₂]
  have lk₁ : N₁≤k := by dsimp [n] at nk; linarith [le_abs_self N₁,abs_nonneg N₀,abs_nonneg N₂]
  have lk₂ : N₂≤k := by dsimp [n] at nk; linarith [le_abs_self N₂,abs_nonneg N₀,abs_nonneg N₁]
  have mk : M∣k := ⟨U^2*V^2*R*n,by dsimp [k,L]; ring⟩
  have rk : (R:ℤ)∣k := ⟨M*U^2*V^2*n,by dsimp [k,L]; ring⟩
  have uk : U∣k := ⟨M*U*V^2*R*n,by dsimp [k,L]; ring⟩
  have vk : V∣k := ⟨M*U^2*V*R*n,by dsimp [k,L]; ring⟩
  let s := p.s+k*i
  let t := p.t+k*j
  have pos : 0<hessian a b c d s t ∧ ¬IsSquare (hessian a b c d s t) := by
    simpa only [s,t,hessian,add_comm] using after₀ k lk₀
  have fv : f s t=form A B C D k 1 := by
    simpa only [s,t,A,B,C,D,f,one_mul,add_comm] using substitution a b c d i j p.s p.t k 1
  have pv : polar a b c d s t p.u p.v=E+k*G := by dsimp [s,t,E,G,polar,quadratic]; ring
  have gap : polar a b c d s t p.u p.v+f s t≠0 := by
    rw [pv,fv,add_linear]; exact after₁ k lk₁
  have content : polar a b c d s t p.u p.v-3*f s t≠0 := by
    rw [pv,fv,sub_triple]; exact after₂ k lk₂
  have xp : p.u+s=X+k*i := by dsimp [s,X]; ring
  have yp : p.v+t=Y+k*j := by dsimp [t,Y]; ring
  have xm : p.u-s=Z-k*i := by dsimp [s,Z]; ring
  have ym : p.v-t=W-k*j := by dsimp [t,W]; ring
  have sign_shift (m v w : ℤ) (dv : m∣k) : v-k*w ≡ v [ZMOD m] := by
    simpa only [neg_mul,sub_eq_add_neg] using shift_mod (dvd_neg.mpr dv) v w
  have pluscon (m : ℤ) (dv : m∣k) : f (X+k*i) (Y+k*j) ≡ f X Y [ZMOD m] :=
    form_congr a b c d (shift_mod dv X i) (shift_mod dv Y j)
  have minuscon (m : ℤ) (dv : m∣k) : f (Z-k*i) (W-k*j) ≡ f Z W [ZMOD m] :=
    form_congr a b c d (sign_shift m Z i dv) (sign_shift m W j dv)
  refine ⟨⟨p.u,p.v,s,t,p.mid_nonzero,?_,?_,?_,pos.1,pos.2,content,gap⟩⟩
  · unfold PrimitivePair
    rw [xp,yp,xm,ym]
    refine ⟨shift_primitive p.pair.1 uk,?_,?_⟩
    · simpa only [Z,W,neg_mul,sub_eq_add_neg] using shift_primitive p.pair.2.1 (dvd_neg.mpr vk)
    · apply preserve_pair p.pair.2.2 (pluscon _ rk) (minuscon _ rk)
      intro q _ p₁ p₂
      exact_mod_cast bound k q p₁ p₂
  · rw [xp,yp]; exact CubicValueCRT.transfer_coprime p.plus_unit (pluscon _ mk).dvd
  · rw [xm,ym]; exact CubicValueCRT.transfer_coprime p.minus_unit (minuscon _ mk).dvd

#print axioms prepare
end ThreeCubesResearch.CubicGapSeeds
