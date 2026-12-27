import Dec27IDInverse

/-! An infinite set of parameters whose twist denominators are uniformly controlled. -/
namespace ThreeCubesResearch.ID.Twist.Inverse

def base (n S : ℤ) : ℤ := Int.gcd n (S^3)

theorem base_ne {n : ℤ} (hn : n ≠ 0) (S : ℤ) : base n S ≠ 0 := by
  exact ne_zero_of_dvd_ne_zero hn (Int.gcd_dvd_left _ _)

private theorem integral_value {g n S N R x y : ℚ} (hg : g ≠ 0)
    (hn : n=g*N) (hs : S^3=g*R) (hb : g=n*x+S^3*y) (m : ℚ) :
    g * norm n S (S^2*y/g + N*m) =
      n * (N^2*(x-S*m)^3 + R^2*y^3 + 3*S*R*N*m*y^2 + 3*S^2*N^2*m^2*y + g*N^3*m^3) := by
  have h1 : 1-S*(S^2*y/g+N*m) = N*(x-S*m) := by
    apply mul_left_cancel₀ hg
    field_simp
    linear_combination hb + x*hn
  have h2 : g*(S^2*y/g+N*m)^3 =
      R^2*y^3 + 3*S*R*N*m*y^2 + 3*S^2*N^2*m^2*y + g*N^3*m^3 := by
    rw [show R=S^3/g from (eq_div_iff hg).mpr (by rw [hs,mul_comm])]
    field_simp
    ring
  unfold norm
  rw [h1,mul_add,mul_left_comm g n,h2,hn]
  ring

theorem many {n : ℤ} (hn : n ≠ 0) (S : ℤ) :
    Set.Infinite {t : ℚ | ∃ J : ℤ, (base n S:ℚ)*norm n S t = (n:ℚ)*J} := by
  let g := base n S
  let x := Int.gcdA n (S^3)
  let y := Int.gcdB n (S^3)
  have hg : g≠0 := base_ne hn S
  obtain ⟨N,hN⟩ := (show g ∣ n from Int.gcd_dvd_left _ _)
  obtain ⟨R,hR⟩ := (show g ∣ S^3 from Int.gcd_dvd_right _ _)
  have hb : g=n*x+S^3*y := Int.gcd_eq_gcd_ab _ _
  let f := fun m : ℤ => (S:ℚ)^2*y/g + (N:ℚ)*m
  have hN0 : (N:ℚ) ≠ 0 := by exact_mod_cast right_ne_zero_of_mul (hN ▸ hn : g*N ≠ 0)
  have hi : Function.Injective f := by
    intro i j h
    exact_mod_cast mul_left_cancel₀ hN0 (add_left_cancel h)
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨m,rfl⟩
  refine ⟨N^2*(x-S*m)^3 + R^2*y^3 + 3*S*R*N*m*y^2 + 3*S^2*N^2*m^2*y + g*N^3*m^3,?_⟩
  push_cast
  exact integral_value (g:=(g:ℚ)) (N:=N) (R:=R) (x:=x) (y:=y)
    (Int.cast_ne_zero.mpr hg) (by exact_mod_cast hN) (by exact_mod_cast hR)
    (by exact_mod_cast hb) m

section Finite
open Polynomial

variable {n S U B : ℚ}

theorem norm_fiber (h : n ≠ S^3) (w : ℚ) :
    Set.Finite {t : ℚ | norm n S t = w} := by
  by_contra hi
  let p : ℚ[X] := (1-Polynomial.C S*X)^3+Polynomial.C n*X^3
  have hp : p=Polynomial.C w := eq_of_infinite_eval_eq _ _ ((Set.not_finite.mp hi).mono (by
    intro t ht
    simpa only [Set.mem_ofPred_eq,p,eval_add,eval_pow,eval_sub,eval_one,eval_mul,
      eval_C,eval_X,norm] using ht))
  have hf (t : ℚ) : norm n S t = w := by
    have he := congrArg (Polynomial.eval t) hp
    simpa only [p,eval_add,eval_pow,eval_sub,eval_one,eval_mul,eval_C,eval_X,norm] using he
  have hf' := fun t => show (1-S*t)^3+n*t^3=w from hf t
  exact h (by linear_combination (hf' 2 - 3*hf' 1 + 3*hf' 0 - hf' (-1))/6)

theorem gate_zeros (h : n ≠ S^3) : Set.Finite {t : ℚ | gate n S t = 0} := by
  by_contra hi
  let p : ℚ[X] := Polynomial.C n*X^2-Polynomial.C S*(1-Polynomial.C S*X)^2
  have hp : p=0 := eq_of_infinite_eval_eq _ _ ((Set.not_finite.mp hi).mono (by
    intro t ht
    simpa only [Set.mem_ofPred_eq,p,eval_zero,eval_pow,eval_sub,eval_one,eval_mul,
      eval_C,eval_X,gate] using ht))
  have hf (t : ℚ) : n*t^2-S*(1-S*t)^2=0 := by
    have he := congrArg (Polynomial.eval t) hp
    simpa only [p,eval_zero,eval_pow,eval_sub,eval_one,eval_mul,eval_C,eval_X] using he
  exact h (by linear_combination (hf 1 - 2*hf 0 + hf (-1))/2)

theorem turn_fiber (h : n ≠ S^3) (hn : n ≠ 0) (hu : U ≠ 0) (hb : B ≠ 0) (q : ℚ) :
    Set.Finite {t : ℚ | turn n S U B t = q} := by
  apply (norm_fiber h (n*q/(3*U*B^2))).subset
  intro t ht
  change turn n S U B t = q at ht
  change norm n S t = _
  unfold turn at ht
  field_simp at ht ⊢
  linear_combination ht

end Finite

theorem move {n S U B : ℤ} (hn : n ≠ 0) (hs : n ≠ S^3) (hU : U ≠ 0) (hB : B ≠ 0)
    {F : Set ℚ} (hf : F.Finite) :
    ∃ t : ℚ, gate n S t ≠ 0 ∧ norm n S t ≠ 0 ∧ turn n S U B t ∉ F ∧
      ∃ J : ℤ, (base n S:ℚ)*norm n S t=(n:ℚ)*J := by
  have hs' : (n:ℚ) ≠ (S:ℚ)^3 := by exact_mod_cast hs
  have hfin : (⋃ q ∈ F, {t : ℚ | turn n S U B t = q}).Finite :=
    hf.biUnion (fun q _ => turn_fiber hs' (Int.cast_ne_zero.mpr hn)
      (Int.cast_ne_zero.mpr hU) (Int.cast_ne_zero.mpr hB) q)
  obtain ⟨t,ht,ht'⟩ := (many hn S).exists_notMem_finite
    ((gate_zeros hs').union ((norm_fiber hs' 0).union hfin))
  refine ⟨t,fun hh => ht' (Or.inl hh),fun hh => ht' (Or.inr (Or.inl hh)),?_,ht⟩
  intro hh
  exact ht' (Or.inr (Or.inr <| Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr ⟨hh,rfl⟩⟩))

#print axioms many
#print axioms move

end ThreeCubesResearch.ID.Twist.Inverse
