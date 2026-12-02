import CubicGapParallelSelection

/-! Combination of the finite chart certificate, parallel-line selection,
and the returning Pell conic. -/
noncomputable section
namespace ThreeCubesResearch.CubicGapSimultaneousSix
open CubicGapCrossedGeometry CubicGapBoundaryBasis CubicGapBoundaryRays
open CubicGapGoodWidths CubicGapParallelSelection Polynomial

private theorem avoid (B : ℤ[X]) (bn : B≠0) (a d : ℤ) (dn : d≠0) :
    ∃ k : ℤ, B.eval (a+k*d)≠0 := by
  classical
  have inj : Function.Injective (fun k : ℤ => a+k*d) :=
    fun i j eqn => mul_right_cancel₀ dn (add_left_cancel eqn)
  obtain ⟨k,hk⟩ := (B.roots.toFinset.finite_toSet.preimage inj.injOn).exists_notMem
  exact ⟨k,fun zero => hk (Multiset.mem_toFinset.mpr ((mem_roots bn).mpr zero))⟩

private def heightPoly (F : Coefficients) (s t a b : ℤ) : ℤ[X] :=
  C (3*chart F s t 3)*X^2+
    C (polar F s t (a+s) (b+t)-polar F s t a b-3*chart F s t 3)*X+C (polar F s t a b)

private theorem height_eval (F : Coefficients) (s t a b k : ℤ) :
    (heightPoly F s t a b).eval k=polar F s t (a+k*s) (b+k*t) := by
  simp [heightPoly,polar,chart,TangentPencil.atBinary]; ring

private theorem clean_from (R A D : ℤ) (cp : IsCoprime R A)
    (bound : ∀ p : ℤ, p∣A → p∣D → p∣R) : IsCoprime A D := by
  rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_def]
  apply Nat.coprime_of_dvd
  intro p hp a b
  have i := Int.natCast_dvd.mpr a
  exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (cp.isUnit_of_dvd' (bound _ i (Int.natCast_dvd.mpr b)) i)

/-- Starting at an arbitrary primitive prepared midpoint, deform it to a
globally clean midpoint on a nonexceptional level. The original shift is
retained. The new input product may avoid any prescribed modulus. -/
theorem clean_seed {F : Coefficients} {n s t u v : ℤ} (f : chart F s t 3≠0)
    (old : IsCoprime (chart F (u+s) (v+t) 3) (chart F (u-s) (v-t) 3))
    (small : ∀ p : ℕ, p.Prime → p≤6 → ¬(p:ℤ)∣inputs F s t u v)
    (B T : ℤ[X]) (bn : B≠0) (tn : T≠0)
    (widths : ∀ j k p : ℤ, ∀ σ : Perm,
      let x := u+j*t+k*s
      let y := v-j*s+k*t
      p∣inputs F s t x y → p∣output F n s t x y σ → p∣B.eval ((s^2+t^2)*j))
    (M : ℤ) (mn : M≠0) :
    ∃ x y : ℤ, (x≠0 ∨ y≠0) ∧ polar F s t x y-3*chart F s t 3≠0 ∧
      polar F s t x y+chart F s t 3≠0 ∧ T.eval (polar F s t x y)≠0 ∧
      IsCoprime M (inputs F s t x y) ∧ ∀ σ : Perm, IsCoprime (inputs F s t x y) (output F n s t x y σ) := by
  let z := 720*chart F s t 3
  have zn : z≠0 := mul_ne_zero (by decide) f
  have wpos : 0<s^2+t^2 := by
    by_contra! bad
    have hs : s=0 := by by_contra h; nlinarith [sq_pos_of_ne_zero h,sq_nonneg t]
    have ht : t=0 := by by_contra h; nlinarith [sq_pos_of_ne_zero h,sq_nonneg s]
    exact f (by simp [chart,TangentPencil.atBinary,hs,ht])
  obtain ⟨j₀,hj⟩ := avoid B bn 0 ((s^2+t^2)*z) (mul_ne_zero wpos.ne' zn)
  let j := j₀*z
  let R := B.eval ((s^2+t^2)*j)
  have rn : R≠0 := by simpa only [R,j,zero_add,mul_left_comm,mul_comm,mul_assoc] using hj
  let N := (R*M).natAbs
  have nn : N≠0 := Int.natAbs_ne_zero.mpr (mul_ne_zero rn mn)
  obtain ⟨k₀,unit⟩ := select_parallel F s t u v j (dvd_mul_left z j₀) old small N nn
  let a := u+j*t
  let b := v-j*s
  let H := heightPoly F s t a b
  have hd : H.natDegree=2 := by
    have nz : 3*chart F s t 3≠0 := mul_ne_zero (by decide) f
    dsimp [H,heightPoly]; compute_degree!
  let P : ℤ[X] := X*(X-C (3*chart F s t 3))*(X+C (chart F s t 3))*T
  have pn : P≠0 := by
    have minus : (X-C (3*chart F s t 3):ℤ[X])≠0 := X_sub_C_ne_zero _
    have plus : (X+C (chart F s t 3):ℤ[X])≠0 := by simpa using (X_sub_C_ne_zero (-chart F s t 3))
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero X_ne_zero minus) plus) tn
  have comp : P.comp H≠0 := by
    intro eq
    have flat := ((comp_eq_zero_iff.mp eq).resolve_left pn).2
    have hh := congrArg natDegree flat
    simp only [hd,natDegree_C] at hh
    contradiction
  obtain ⟨i,good⟩ := avoid (P.comp H) comp k₀ N (by exact_mod_cast nn)
  let k := k₀+i*N
  let x := a+k*s
  let y := b+k*t
  have checks : polar F s t x y≠0 ∧ polar F s t x y-3*chart F s t 3≠0 ∧
      polar F s t x y+chart F s t 3≠0 ∧ T.eval (polar F s t x y)≠0 := by
    simpa only [eval_comp,P,eval_mul,eval_X,eval_add,eval_sub,eval_C,H,height_eval,k,x,y,
      mul_ne_zero_iff,and_assoc] using good
  have cp : IsCoprime (R*M) (inputs F s t x y) := by
    apply (IsCoprime.abs_left_iff ..).mp
    simpa only [N,Int.natCast_natAbs,x,y,k,a,b] using unit i
  refine ⟨x,y,?_,checks.2.1,checks.2.2.1,checks.2.2.2,cp.of_mul_left_right,fun σ => ?_⟩
  · by_contra! zero
    exact checks.1 (by simp [polar,zero.1,zero.2])
  · exact clean_from R _ _ cp.of_mul_left_left (fun p => widths j k p σ)

#print axioms clean_seed
open CubicGapCrossedReturn

/-- Every pencil with the displayed finite basis and initial local units
has a positive fixed gap along an unbounded Pell subsequence whose two
input denominators are coprime to all six raw chord denominators. -/
theorem all_six_avoiding {F : Coefficients} {n s t u v : ℤ} (cert : Witnesses F s t)
    (dir : s≠0 ∨ t≠0) (nf : ∀ x y : ℤ, x≠0 ∨ y≠0 → chart F x y 3≠0)
    (base : ∃ i : Fin 3, IsCoprime (chart F (X:ℚ[X]) 1 3) (chart F (X:ℚ[X]) 1 i.castSucc))
    (pos : 0<CubicGapDirections.hessian (F 0 3) (F 1 3) (F 2 3) (F 3 3) s t)
    (ns : ¬IsSquare (CubicGapDirections.hessian (F 0 3) (F 1 3) (F 2 3) (F 3 3) s t))
    (oldPair : IsCoprime (chart F (u+s) (v+t) 3) (chart F (u-s) (v-t) 3))
    (small : ∀ p : ℕ, p.Prime → p≤6 → ¬(p:ℤ)∣inputs F s t u v) :
    ∀ M : ℤ, M≠0 → ∃ K : ℤ, 0<K ∧ ∀ H : ℤ, ∃ x y : ℤ,
      CubicGapReturn.PrimitivePair (F 0 3) (F 1 3) (F 2 3) (F 3 3) x y s t ∧
      H < |chart F (x+s) (y+t) 3| ∧ H < |chart F (x-s) (y-t) 3| ∧
      abs (|chart F (x+s) (y+t) 3|-|chart F (x-s) (y-t) 3|)=K ∧
      IsCoprime M (inputs F s t x y) ∧ ∀ σ : Perm, IsCoprime (inputs F s t x y) (output F n s t x y σ) := by
  intro M mn
  have top : F 0 3≠0 := by simpa [chart,TangentPencil.atBinary] using nf 1 0 (Or.inl one_ne_zero)
  have finite := all_rays_from_basis cert n dir nf base
  obtain ⟨B,bn,widths⟩ := eliminate_widths F n s t u v top finite
  obtain ⟨T,tn,levels⟩ := levels_from_rays F n s t top finite
  obtain ⟨a,b,nz,content,gap,tnon,munit,clean⟩ := clean_seed (nf _ _ dir) oldPair small B T bn tn widths M mn
  have prim := original_primitive F n s t a b (clean 1)
  refine ⟨2*|polar F s t a b+chart F s t 3|,mul_pos (by decide) (abs_pos.mpr gap),?_⟩
  intro H
  have pair (x y : ℤ) : old (chart F) s t x y=inputs F s t x y := by simp [old,input,inputs,sub_eq_add_neg]
  have out (x y : ℤ) (σ : Perm) : crossed (chart F) n s t x y σ 3=output F n s t x y σ := by
    simp [crossed,input,output,sub_eq_add_neg]
  have pol (x y : ℤ) : CubicGapDirections.polar (F 0 3) (F 1 3) (F 2 3) (F 3 3) s t x y=polar F s t x y := rfl
  have pden (x y : ℤ) : chart F x y 3=PrimeDenominatorForms.form (F 0 3) (F 1 3) (F 2 3) (F 3 3) x y := rfl
  let R := T.eval (polar F s t a b)*M
  have rn : R≠0 := mul_ne_zero tnon mn
  have mr : M∣|R| := (dvd_abs ..).mpr (dvd_mul_left ..)
  obtain ⟨x,y,cx,cy,primitive,_,hi₁,hi₂,g,ok⟩ := return_congr (n:=n) (chart F) pden nf pos ns nz content gap (abs_pos.mpr rn)
    (by simpa only [pair,out] using clean)
    (by intro m x y hx hy σ; rw [out,out]; exact congr_output F n s t m x y a b hx hy σ)
    (by
      intro x y lev σ q _ h₁ h₂
      rw [pol,pol] at lev
      rw [pair] at h₁
      rw [out] at h₂
      have dv := levels x y q σ h₁ h₂
      rw [lev] at dv
      exact (dvd_abs ..).mpr (dv.trans (dvd_mul_right ..))) prim H
  have xx := cx.of_dvd mr
  have yy := cy.of_dvd mr
  have cong : inputs F s t x y≡inputs F s t a b [ZMOD M] :=
    (CubicGapReturn.form_congr _ _ _ _ (xx.add_right s) (yy.add_right t)).mul
      (CubicGapReturn.form_congr _ _ _ _ (xx.sub_right s) (yy.sub_right t))
  refine ⟨x,y,primitive,?_,?_,?_,CubicValueCRT.transfer_coprime munit cong.dvd,?_⟩
  · simpa only [input] using hi₁
  · simpa only [input,sub_eq_add_neg] using hi₂
  · simpa only [input,pol,pden,sub_eq_add_neg] using g
  · simpa only [pair,out] using ok

theorem all_six {F : Coefficients} {n s t u v : ℤ} (cert : Witnesses F s t)
    (dir : s≠0 ∨ t≠0) (nf : ∀ x y : ℤ, x≠0 ∨ y≠0 → chart F x y 3≠0)
    (base : ∃ i : Fin 3, IsCoprime (chart F (X:ℚ[X]) 1 3) (chart F (X:ℚ[X]) 1 i.castSucc))
    (pos : 0<CubicGapDirections.hessian (F 0 3) (F 1 3) (F 2 3) (F 3 3) s t)
    (ns : ¬IsSquare (CubicGapDirections.hessian (F 0 3) (F 1 3) (F 2 3) (F 3 3) s t))
    (oldPair : IsCoprime (chart F (u+s) (v+t) 3) (chart F (u-s) (v-t) 3))
    (small : ∀ p : ℕ, p.Prime → p≤6 → ¬(p:ℤ)∣inputs F s t u v) :
    ∃ K : ℤ, 0<K ∧ ∀ H : ℤ, ∃ x y : ℤ,
      CubicGapReturn.PrimitivePair (F 0 3) (F 1 3) (F 2 3) (F 3 3) x y s t ∧
      H < |chart F (x+s) (y+t) 3| ∧ H < |chart F (x-s) (y-t) 3| ∧
      abs (|chart F (x+s) (y+t) 3|-|chart F (x-s) (y-t) 3|)=K ∧
      ∀ σ : Perm, IsCoprime (inputs F s t x y) (output F n s t x y σ) := by
  obtain ⟨K,kp,grow⟩ := all_six_avoiding (n:=n) cert dir nf base pos ns oldPair small 1 one_ne_zero
  refine ⟨K,kp,fun H => ?_⟩
  obtain ⟨x,y,prim,a,b,g,_,six⟩ := grow H
  exact ⟨x,y,prim,a,b,g,six⟩

#print axioms all_six_avoiding
#print axioms all_six
end ThreeCubesResearch.CubicGapSimultaneousSix
