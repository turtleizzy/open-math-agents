import Dec26SplitPatch

/-! For an inert prime, all residues are cubes. The p projective
directions x+ω give p distinct ratios after conjugation. They cannot
all be roots of a polynomial of degree (p+1)/3. -/
namespace ThreeCubesResearch.CubicPatch
open EisensteinResidual CubicJacobi CubicPower Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

lemma misses_root {K : Type} [Field K] {R : ZMod p → K} (hi : Function.Injective R)
    {h : ℕ} (h0 : 0<h) (hl : h<p) : ∃ x : ZMod p, R x^h≠1 := by
  classical
  by_contra! bad
  let f := (X:K[X])^h-C 1
  have hn : f≠0 := X_pow_sub_C_ne_zero h0 1
  have hh : (Finset.univ : Finset (ZMod p)).card ≤ f.roots.toFinset.card :=
    Finset.card_le_card_of_injOn R (s:=Finset.univ) (t:=f.roots.toFinset)
      (by
        intro a _
        rw [Finset.mem_coe,Multiset.mem_toFinset,mem_roots hn]
        simp [IsRoot,f,bad a]) hi.injOn
  have h' := hh.trans (f.roots.toFinset_card_le.trans (card_roots' f))
  rw [Finset.card_univ,ZMod.card] at h'
  exact (Nat.not_le.mpr hl) (by simpa only [f,natDegree_X_pow_sub_C] using h')

lemma inert_cube (ip : p%3=2) (a : ZMod p) : ∃ u : ZMod p, u^3=a := by
  by_cases na : a=0
  · exact ⟨0,by simp [na]⟩
  refine ⟨a^((2*p-1)/3),?_⟩
  rw [←pow_mul,show (2*p-1)/3*3=(p-1)*2+1 by omega,pow_succ,pow_mul,
    ZMod.pow_card_sub_one_eq_one na,one_pow,one_mul]

lemma inert_directions (ip : p%3=2) (k : ℕ) {K : Type} [Field K] (g : ZMod p →+* K)
    {w : K} (hw : IsPrimitiveRoot w 3) :
    ∃ x : ZMod p, x^2-x+1≠0 ∧
      (w^k*(g x+w))^((p+1)/3) ≠ ((w^2)^k*(g x+w^2))^((p+1)/3) := by
  have nw := (hw.isUnit (by decide)).ne_zero
  have h3 := hw.pow_eq_one
  have ne := hw.ne_one (by decide)
  have wd := conjugate_distinct h3 ne
  have h0 (x : ZMod p) : g x≠w := by
    intro e
    apply wd
    obtain ⟨i,hi⟩ : ∃ i, p=3*i+2 := ⟨p/3,by omega⟩
    calc
      w = (g x)^p := by rw [←map_pow,ZMod.pow_card,e]
      _ = w^2 := by rw [e,hi,pow_add,pow_mul,h3,one_pow,one_mul]
  have n1 (x : ZMod p) : g x+w≠0 := by
    intro e
    exact h0 (-x) (by rw [map_neg];linear_combination -e)
  have n2 (x : ZMod p) : g x+w^2≠0 := by
    intro e
    have h : g (-x)=w^2 := by rw [map_neg];linear_combination -e
    exact h0 ((-x)^2) (by rw [map_pow,h,←pow_mul,show 2*2=3+1 from rfl,pow_succ,h3,one_mul])
  let R := fun x : ZMod p => (w^k*(g x+w))/((w^2)^k*(g x+w^2))
  have nd (a : ZMod p) : (w^2)^k*(g a+w^2)≠0 := mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ nw)) (n2 a)
  have hi : Function.Injective R := by
    intro a b e
    have eq := (div_eq_div_iff (nd a) (nd b)).mp e
    have ha := mul_ne_zero (pow_ne_zero k nw) (pow_ne_zero k (pow_ne_zero 2 nw))
    apply g.injective
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ (mul_ne_zero ha (sub_ne_zero.mpr wd))
    linear_combination -eq
  obtain ⟨x,hx⟩ := misses_root hi (h:=(p+1)/3) (by omega) (by omega)
  refine ⟨x,?_,?_⟩
  · intro h
    have hg := congrArg g h
    rw [map_add,map_sub,map_pow,map_one,map_zero] at hg
    apply mul_ne_zero (n1 x) (n2 x)
    simpa only [mul_one] using (norm_eval h3 ne (g x) 1).trans (by simpa using hg)
  · intro e
    apply hx
    dsimp only [R]
    rw [div_pow,e,div_self (pow_ne_zero _ (nd x))]

theorem inert_boundary (ip : p%3=2) (k : ℕ) : Boundary p k := by
  let K := AlgebraicClosure (ZMod p)
  let g : ZMod p →+* K := ZMod.castHom (dvd_refl p) K
  let : NeZero ((3:ℕ):ZMod p) := ⟨CubicFrobenius.three_nonzero (ZMod p) ip⟩
  obtain ⟨w,hw⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K 3
  obtain ⟨x,nx,hx⟩ := inert_directions ip k g hw
  obtain ⟨u,hu⟩ := inert_cube ip (-x^3-1)
  refine ⟨x,1,u,by rw [hu];ring,by simpa using nx,K,inferInstance,g,w,
    hw.pow_eq_one,hw.ne_one (by decide),?_⟩
  simpa [exponentAt,ip] using hx

theorem boundary (ne : p≠3) (k : ℕ) : Boundary p k := by
  by_cases h : p%3=1
  · exact split_boundary h k
  exact inert_boundary (CubicLocal.inert hp.out ne h).2 k

#print axioms boundary
end ThreeCubesResearch.CubicPatch
