import Dec29FXGaleMap

/-! Complements of two columns intersect the rank-one locus only on columns. -/

namespace ThreeCubesResearch.FX.Gale
open Matrix Finset
variable {K : Type*} [Field K] {P : Columns K} {x : Three K} {d : Six K}

def separates (P : Columns K) : Prop :=
  ∀ i j k : Fin 6, i ≠ j → i ≠ k →
    ∃ L : Three K →ₗ[K] K, L (P.col i) ≠ 0 ∧ L (P.col j) = 0 ∧ L (P.col k) = 0

theorem contractions (hx : expands P x d) (L M : Three K →ₗ[K] K) :
    L x * M x = ∑ i, d i * L (P.col i) * M (P.col i) := by
  have e (i : Fin 3) : x i • x = ∑ j, (d j * P i j) • P.col j := by
    funext k
    simpa only [Finset.sum_apply, Pi.smul_apply, col_apply, smul_eq_mul, mul_assoc] using hx i k
  have f : L x • x = ∑ j, (d j * L (P.col j)) • P.col j := by
    funext k
    have h := congrArg L (e k)
    simp only [map_sum, map_smul, smul_eq_mul] at h
    simp only [Finset.sum_apply, Pi.smul_apply, col_apply, smul_eq_mul]
    rw [mul_comm, h]
    apply sum_congr rfl
    intro j _
    ring
  simpa only [map_sum, map_smul, smul_eq_mul] using congrArg M f

private theorem nonzero_row (hp : separates P) (hx : expands P x d)
    {i j k l : Fin 6} (hi : d i ≠ 0) (hij : i ≠ j)
    (h : ∀ t, d t ≠ 0 → t=i ∨ t=j ∨ t=k ∨ t=l)
    {L : Three K →ₗ[K] K} (Li : L (P.col i) ≠ 0)
    (Lk : L (P.col k) = 0) (Ll : L (P.col l) = 0) :
    L x ≠ 0 := by
  obtain ⟨M,Mi,Mj,_⟩ := hp i j j hij hij
  have e := contractions hx L M
  rw [sum_eq_single_of_mem i (mem_univ _)] at e
  · intro hz
    exact (mul_ne_zero (mul_ne_zero hi Li) Mi) (by rw [←e,hz,zero_mul])
  · intro t _ ht
    by_cases dt : d t = 0
    · simp [dt]
    rcases h t dt with eq|eq|eq|eq
    · exact (ht eq).elim
    · rw [eq,Mj,mul_zero]
    · rw [eq,Lk,mul_zero,zero_mul]
    · rw [eq,Ll,mul_zero,zero_mul]

private theorem four (hp : separates P) (hx : expands P x d)
    {i j k l : Fin 6} (hi : d i ≠ 0) (hk : d k ≠ 0)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hkj : k ≠ j) (hkl : k ≠ l)
    (h : ∀ t, d t ≠ 0 → t=i ∨ t=j ∨ t=k ∨ t=l) : False := by
  obtain ⟨L,Li,Lk,Ll⟩ := hp i k l hik hil
  obtain ⟨M,Mk,Mi,Mj⟩ := hp k i j hik.symm hkj
  have le := nonzero_row hp hx hi hij h Li Lk Ll
  have me := nonzero_row hp hx hk hkl (k:=i) (l:=j)
    (fun t ht => by rcases h t ht with e|e|e|e <;> simp [e]) Mk Mi Mj
  apply mul_ne_zero le me
  rw [contractions hx L M]
  apply sum_eq_zero
  intro t _
  by_cases dt : d t = 0
  · simp [dt]
  rcases h t dt with e|e|e|e <;> simp [e,Mi,Mj,Lk,Ll]

theorem two_zeros (hp : separates P) (hx : expands P x d)
    {u v : Fin 6} (hu : d u = 0) (hv : d v = 0) (hne : u ≠ v)
    {i k : Fin 6} (hi : d i ≠ 0) (hk : d k ≠ 0) : i = k := by
  by_contra hik
  have iu : i ≠ u := fun e => hi (e.symm ▸ hu)
  have iv : i ≠ v := fun e => hi (e.symm ▸ hv)
  have ku : k ≠ u := fun e => hk (e.symm ▸ hu)
  have kv : k ≠ v := fun e => hk (e.symm ▸ hv)
  let S : Finset (Fin 6) := {i,k,u,v}
  have cs : S.card = 4 := by simp [S, hik,iu,iv,ku,kv,hne]
  have c : (univ \ S).card = 2 := by rw [card_sdiff_of_subset (subset_univ _),cs]; decide
  obtain ⟨j,l,_,eq⟩ := card_eq_two.mp c
  have hj : j ∉ S := (mem_sdiff.mp (show j ∈ univ \ S by rw [eq]; simp)).2
  have hl : l ∉ S := (mem_sdiff.mp (show l ∈ univ \ S by rw [eq]; simp)).2
  have ii : i ∈ S := by simp [S]
  have kk : k ∈ S := by simp [S]
  refine four (j:=j) (l:=l) hp hx hi hk (fun e => hj (e ▸ ii)) hik
    (fun e => hl (e ▸ ii)) (fun e => hj (e ▸ kk)) (fun e => hl (e ▸ kk)) ?_
  · intro t ht
    by_cases ts : t ∈ S
    · simp only [S,mem_insert,mem_singleton] at ts
      rcases ts with ti|tk|tu|tv
      · exact .inl ti
      · exact .inr (.inr (.inl tk))
      · exact (ht (tu.symm ▸ hu)).elim
      · exact (ht (tv.symm ▸ hv)).elim
    · have e : t ∈ univ \ S := mem_sdiff.mpr ⟨mem_univ _,ts⟩
      rw [eq,mem_insert,mem_singleton] at e
      exact e.elim (fun tj => .inr (.inl tj)) (fun tl => .inr (.inr (.inr tl)))


theorem conic_intersection (hp : separates P) (hx : expands P x d) (hn : x ≠ 0)
    {u v : Fin 6} (hu : d u = 0) (hv : d v = 0) (hne : u ≠ v) :
    ∃ (i : Fin 6) (t : K), i ≠ u ∧ i ≠ v ∧ t ≠ 0 ∧ P.col i = t • x := by
  have ex : ∃ i, d i ≠ 0 := by
    by_contra! z
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
    change x j ≠ 0 at hj
    exact mul_ne_zero hj hj (by simp [hx j j,z])
  obtain ⟨i,hi⟩ := ex
  have e (j k : Fin 3) : P.col i j * P.col i k = (d i)⁻¹ * (x j * x k) := by
    rw [hx j k, sum_eq_single_of_mem i (mem_univ _)]
    · rw [← mul_assoc,inv_mul_cancel₀ hi,one_mul]
      rfl
    · intro l _ hl
      have h : d l = 0 := by
        by_contra nz
        exact hl (two_zeros hp hx hu hv hne nz hi)
      rw [h,zero_mul]
  obtain ⟨t,ht,et⟩ := projective_outer hn (inv_ne_zero hi) e
  exact ⟨i,t,fun f => hi (f.symm ▸ hu),fun f => hi (f.symm ▸ hv),ht,et⟩

theorem nonzero_product (hp : separates P) (hx : expands P x d) (hn : x ≠ 0)
    (hc : ∀ i, d i = 0 → ∃ j, i ≠ j ∧ d j = 0)
    (hcol : ∀ i (t : K), t ≠ 0 → P.col i ≠ t • x) : ∏ i, d i ≠ 0 := by
  intro e
  obtain ⟨i,_,hi⟩ := prod_eq_zero_iff.mp e
  obtain ⟨j,ne,hj⟩ := hc i hi
  obtain ⟨l,t,_,_,ht,eq⟩ := conic_intersection hp hx hn hi hj ne
  exact hcol l t ht eq

#print axioms contractions
#print axioms two_zeros
#print axioms conic_intersection
#print axioms nonzero_product
end ThreeCubesResearch.FX.Gale
