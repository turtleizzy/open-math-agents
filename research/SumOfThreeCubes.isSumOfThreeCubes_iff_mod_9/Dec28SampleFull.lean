import Dec28SampleNormal

/-! Nine distinct integer points always give full rank for a regular normalized system. -/
namespace ThreeCubesResearch.SampleHeight

open Matrix
variable {r : W} {f : ℤ → T} {x d a b : ℚ}

theorem decompose (v : W) : ∃ c l q : T, v=pack c l q := by
  refine ⟨fun j => v (0,j),fun j => v (1,j),fun j => v (2,j),?_⟩
  funext ⟨k,j⟩
  fin_cases k <;> simp [pack]

theorem Normal.full (e : Normal f x d a b) (reg : Regular x) (inj : Function.Injective r) :
    (sample r (values r f)).det≠0 := by
  intro z
  obtain ⟨v,nv,hv⟩ := exists_mulVec_eq_zero_iff.mpr z
  obtain ⟨c,l,q,rfl⟩ := decompose v
  let P : Fin 9 → I := (finProdFinEquiv (m:=3) (n:=3)).symm
  let y := fun i => d*(r (P i):ℚ)
  have ix : Function.Injective y := by
    intro i j eq
    have g : (r (P i):ℚ)=(r (P j):ℚ) := mul_left_cancel₀ e.nd eq
    have h : P i=P j := inj (by exact_mod_cast g)
    exact (finProdFinEquiv (m:=3) (n:=3)).symm.injective h
  have k : coeffs x (adjust a b 1 c) (adjust a b d l) (adjust a b (d^2) q)=0 := by
    apply vanish ix
    intro i
    have h := congrFun hv (P i)
    rw [unpack] at h
    change f (r (P i)) ⬝ᵥ c+r (P i)*(f (r (P i)) ⬝ᵥ l)+
      r (P i)^2*(f (r (P i)) ⬝ᵥ q)=0 at h
    have g := congrArg (fun u : ℤ => (u:ℚ)) h
    push_cast at g
    rw [e.dot _ c one_ne_zero,e.dot _ l e.nd,e.dot _ q (pow_ne_zero 2 e.nd)] at g
    unfold y
    linear_combination g
  obtain ⟨u,v,w⟩ := reg.trivial k
  rw [adjust_zero e.na e.nb one_ne_zero u,adjust_zero e.na e.nb e.nd v,
    adjust_zero e.na e.nb (pow_ne_zero 2 e.nd) w] at nv
  exact nv (by funext ⟨i,j⟩;fin_cases i <;> rfl)

#print axioms Normal.full

end ThreeCubesResearch.SampleHeight
