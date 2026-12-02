import CubicGapBoundaryRays

/-! A finite rational right-inverse certificate for the three numerator
functions proves that no boundary-pole ray is identically bad. -/
noncomputable section
namespace ThreeCubesResearch.CubicGapBoundaryBasis
open CubicPath CubicGapCrossedGeometry CubicGapCrossedReturn CubicGapBoundaryRays
open Polynomial Finset

structure Witnesses (F : Coefficients) (s t : ℤ) where
  r : Fin 3 → ℤ
  weight : Fin 3 → Fin 3 → ℤ
  scale : ℤ
  nonzero : scale≠0
  remote : ∀ i, s-t*r i≠0
  inverse : ∀ i j : Fin 3, ∑ k : Fin 3, weight i k*chart F (r k) 1 j.castSucc =
    if i=j then scale else 0

private theorem detects {F : Coefficients} {s t : ℤ} (cert : Witnesses F s t)
    {K : Type} [Field K] [CharZero K] (h : Fin 3→K) (nz : ∃ i, h i≠0) :
    ∃ k, ∑ j : Fin 3, h j*chart F (cert.r k:K) 1 j.castSucc≠0 := by
  classical
  by_contra! zero
  obtain ⟨i,hi⟩ := nz
  have iv (j : Fin 3) : ∑ k : Fin 3, (cert.weight i k:K)*chart F (cert.r k:K) 1 j.castSucc =
      if i=j then (cert.scale:K) else 0 := by
    have hh := congrArg (Int.castRingHom K) (cert.inverse i j)
    split_ifs at hh ⊢ with he
    · simpa [chart,TangentPencil.atBinary] using hh
    · simpa [chart,TangentPencil.atBinary] using hh
  have z : (∑ k : Fin 3, (cert.weight i k:K)*(∑ j : Fin 3, h j*chart F (cert.r k:K) 1 j.castSucc))=0 := by
    simp [zero]
  simp_rw [Finset.mul_sum,show ∀ k j : Fin 3, (cert.weight i k:K)*(h j*chart F (cert.r k:K) 1 j.castSucc)=
      h j*((cert.weight i k:K)*chart F (cert.r k:K) 1 j.castSucc) by intros; ring] at z
  rw [Finset.sum_comm] at z
  simp_rw [←Finset.mul_sum,iv] at z
  simpa [hi,cert.nonzero] using z

private theorem mix_sum {K : Type*} [CommRing K] (n : K) (P Q : Point K) :
    mix n P Q=(∑ i : Fin 3, P i.castSucc^2*Q i.castSucc)-n*P 3^2*Q 3 := by
  simp [mix,Fin.sum_univ_succ]; ring

private theorem chart_scale {K : Type*} [CommRing K] (F : Coefficients) (a x y : K) :
    chart F (a*x) (a*y)=scale (a^3) (chart F x y) := by
  funext i; dsimp [chart,scale,TangentPencil.atBinary]; ring

private theorem perm_scale {K : Type*} [CommRing K] (a : K) (σ : Perm) (P : Point K) :
    permute σ (scale a P)=scale a (permute σ P) := by
  funext i; refine Fin.lastCases ?_ (fun j => ?_) i
  · change permute σ (scale a P) 3=a*permute σ P 3; simp [scale]
  · simp [scale]

private theorem mix_scale {K : Type*} [CommRing K] (n a b : K) (P Q : Point K) :
    mix n (scale a P) (scale b Q)=a^2*b*mix n P Q := by dsimp [mix,scale]; ring

private theorem kills_left {K : Type*} [Field K] {n a b : K} {P Q : Point K}
    (ap : a≠0) (bp : b≠0) (pzero : P 3=0) (qunit : Q 3≠0) (m : mix n P Q≠0) :
    chord n (scale a P) (scale b Q) 3≠0 := by
  simp [chord,mix_scale,scale,pzero,ap,bp,m,qunit]

private theorem kills_right {K : Type*} [Field K] {n a b : K} {P Q : Point K}
    (ap : a≠0) (bp : b≠0) (punit : P 3≠0) (qzero : Q 3=0) (m : mix n Q P≠0) :
    chord n (scale a P) (scale b Q) 3≠0 := by
  simp [chord,mix_scale,scale,qzero,ap,bp,m,punit]

private theorem ratio {K : Type*} [Field K] [CharZero K] {α r s t : K}
    (one : α-r≠0) (two : s-t*r≠0) (three : s-t*α≠0) :
    ∃ T k : K, T≠0 ∧ k≠0 ∧ α*T-2*s=k*r ∧ T-2*t=k := by
  let T := 2*(s-t*r)/(α-r)
  let k := 2*(s-t*α)/(α-r)
  refine ⟨T,k,div_ne_zero (mul_ne_zero (by norm_num) two) one,
    div_ne_zero (mul_ne_zero (by norm_num) three) one,?_,?_⟩ <;>
    dsimp [T,k] <;> field_simp <;> ring

private theorem evaluate_ray {K : Type} [Field K] [CharZero K] (F : Coefficients)
    (n s t u v : ℤ) (σ : Perm) (α T : K) :
    (ray F n s t u v σ α).eval T=output F n s t (α*T-u) (T-v) σ := by
  change (evalRingHom T) (output F n s t (C α*X-(u:K[X])) (X-(v:K[X])) σ)=_
  rw [map_output]
  simp

/-- Finite right-inverse data, together with the nonvanishing of the cubic at
the shift and at witness directions, eliminate both possible input poles. -/
theorem rays_nonzero {F : Coefficients} {s t : ℤ} (cert : Witnesses F s t)
    (n : ℤ) {K : Type} [Field K] [CharZero K] {α : K} (root : chart F α 1 3=0)
    (alive : ∃ i : Fin 3, chart F α 1 i.castSucc≠0)
    (shift : (s:K)-t*α≠0) (nonroot : ∀ j, chart F (cert.r j:K) 1 3≠0) (σ : Perm) :
    ray F n s t s t σ α≠0 ∧ ray F n s t (-s) (-t) σ α≠0 := by
  let P := chart F α 1
  have pz : P 3=0 := root
  have apart (j : Fin 3) : α-(cert.r j:K)≠0 := by
    intro eqn
    exact nonroot j ((sub_eq_zero.mp eqn) ▸ root)
  have away (j : Fin 3) : (s:K)-t*cert.r j≠0 := by exact_mod_cast cert.remote j
  constructor
  · let h (i : Fin 3) := P (σ.symm i).castSucc^2
    obtain ⟨j,hj⟩ := detects cert h (by obtain ⟨i,hi⟩ := alive; exact ⟨σ i,by simpa [h,P] using hi⟩)
    let Q := chart F (cert.r j:K) 1
    have m : mix (n:K) P (permute σ Q)≠0 := by
      rw [mix_sum,pz]; simp only [permute_first,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,zero_mul,sub_zero]
      intro hz
      have rem := Equiv.sum_comp σ.symm (fun i : Fin 3 => P i.castSucc^2*Q (σ i).castSucc)
      apply hj; simpa [h,Q] using rem.trans hz
    obtain ⟨T,k,Tn,kn,hx,hy⟩ := ratio (apart j) (away j) shift
    intro e
    have ev := congrArg (eval T) e
    rw [evaluate_ray,eval_zero] at ev
    unfold output at ev
    rw [sub_add_cancel,sub_add_cancel,show α*T-s-s=k*cert.r j by linear_combination hx,
      show T-t-t=k*1 by linear_combination hy] at ev
    have sp : chart F (α*T) T=scale (T^3) P := by simpa only [mul_one,mul_comm T α] using chart_scale F T α 1
    rw [sp,chart_scale,perm_scale] at ev
    exact kills_left (pow_ne_zero 3 Tn) (pow_ne_zero 3 kn) pz (by simp [Q,nonroot j]) m ev
  · let h (i : Fin 3) := P (σ i).castSucc^2
    obtain ⟨j,hj⟩ := detects cert h (by obtain ⟨i,hi⟩ := alive; exact ⟨σ.symm i,by simpa [h,P] using hi⟩)
    let Q := chart F (cert.r j:K) 1
    have m : mix (n:K) (permute σ P) Q≠0 := by simpa [mix_sum,pz,h,Q] using hj
    have a : (-(s:K))-(-t)*cert.r j≠0 := by intro eqn; apply away j; linear_combination -eqn
    have b : (-(s:K))-(-t)*α≠0 := by intro eqn; apply shift; linear_combination -eqn
    obtain ⟨T,k,Tn,kn,hx,hy⟩ := ratio (apart j) a b
    intro e
    have ev := congrArg (eval T) e
    rw [evaluate_ray,eval_zero] at ev
    unfold output at ev
    simp only [Int.cast_neg,sub_neg_eq_add,add_sub_cancel_right] at ev
    have sp : chart F (α*T) T=scale (T^3) P := by simpa only [mul_one,mul_comm T α] using chart_scale F T α 1
    rw [show α*T+s+s=k*cert.r j by linear_combination hx,
      show T+t+t=k*1 by linear_combination hy,sp,chart_scale,perm_scale] at ev
    exact kills_right (pow_ne_zero 3 kn) (pow_ne_zero 3 Tn) (nonroot j) (by simp [pz]) m ev

/-- The arithmetic chart assumptions suffice: a nonvanishing binary cubic,
one coprime coordinate over ℚ, and a finite nonsingular numerator matrix. -/
theorem all_rays_from_basis {F : Coefficients} {s t : ℤ} (cert : Witnesses F s t)
    (n : ℤ) (dir : s≠0 ∨ t≠0) (nf : ∀ x y : ℤ, x≠0 ∨ y≠0 → chart F x y 3≠0)
    (base : ∃ i : Fin 3, IsCoprime (chart F (X:ℚ[X]) 1 3) (chart F (X:ℚ[X]) 1 i.castSucc)) :
    ∀ (K : Type) [Field K] [CharZero K] (α : K), chart F α 1 3=0 →
      ∀ σ : Perm, ray F n s t s t σ α≠0 ∧ ray F n s t (-s) (-t) σ α≠0 := by
  intro K _ _ α root σ
  obtain ⟨i,cop⟩ := base
  have ev (j : Fin 4) : aeval (R:=ℚ) α (chart F (X:ℚ[X]) 1 j)=chart F α 1 j := by
    simp [chart,TangentPencil.atBinary]
  have cp := cop.map (aeval (R:=ℚ) α).toRingHom
  change IsCoprime (aeval (R:=ℚ) α (chart F (X:ℚ[X]) 1 3))
    (aeval (R:=ℚ) α (chart F (X:ℚ[X]) 1 i.castSucc)) at cp
  rw [ev,ev,root] at cp
  have alive : ∃ i : Fin 3, chart F α 1 i.castSucc≠0 :=
    ⟨i,by intro e; rw [e] at cp; simpa using cp⟩
  have mapint (x y : ℤ) : ((chart F x y 3:ℤ):K)=chart F (x:K) (y:K) 3 := by
    simp [chart,TangentPencil.atBinary]
  have nr (j : Fin 3) : chart F (cert.r j:K) 1 3≠0 := by
    have nn : ((chart F (cert.r j) 1 3:ℤ):K)≠0 := by exact_mod_cast nf (cert.r j) 1 (Or.inr one_ne_zero)
    simpa only [mapint,Int.cast_one] using nn
  have shift : (s:K)-(t:K)*α≠0 := by
    intro bad
    have h := chart_scale F (t:K) α 1
    have eqn : chart F (s:K) (t:K) 3=0 := by
      have e := congrFun h 3
      simpa [←sub_eq_zero.mp bad,scale,root] using e
    have lift : ((chart F s t 3:ℤ):K)=0 := (mapint s t).trans eqn
    exact nf _ _ dir (by exact_mod_cast lift)
  exact rays_nonzero cert n root alive shift nr σ

/-- The arithmetic chart assumptions suffice: a nonvanishing binary cubic,
one coprime coordinate over ℚ, and a finite nonsingular numerator matrix. -/
theorem levels_with_basis {F : Coefficients} {s t : ℤ} (cert : Witnesses F s t)
    (n : ℤ) (dir : s≠0 ∨ t≠0) (nf : ∀ x y : ℤ, x≠0 ∨ y≠0 → chart F x y 3≠0)
    (base : ∃ i : Fin 3, IsCoprime (chart F (X:ℚ[X]) 1 3) (chart F (X:ℚ[X]) 1 i.castSucc)) :
    ∃ B : Polynomial ℤ, B≠0 ∧ ∀ x y p : ℤ, ∀ σ : Perm,
      p∣inputs F s t x y → p∣output F n s t x y σ → p∣B.eval (polar F s t x y) := by
  have top : F 0 3≠0 := by
    simpa [chart,TangentPencil.atBinary] using nf 1 0 (Or.inl one_ne_zero)
  exact levels_from_rays F n s t top (all_rays_from_basis cert n dir nf base)

#print axioms all_rays_from_basis
#print axioms levels_with_basis
#print axioms rays_nonzero
end ThreeCubesResearch.CubicGapBoundaryBasis
