import Dec30NXEvaluate

/-! A multiplier with coordinates from zero through twelve always suffices for inversion. -/

namespace ThreeCubesResearch.NX
open NormGrid EisensteinResidual MvPolynomial

set_option maxHeartbeats 2000000

theorem conj_mul (n : ℤ) (u v : Vec Eis) :
    NormGrid.conj (mul (n:Eis) u v) = mul (n:Eis) (NormGrid.conj u) (NormGrid.conj v) := by
  apply Vec.ext <;> simp only [mul,NormGrid.conj,star_add,star_mul,star_intCast] <;> ring

noncomputable def test (n x : ℤ) (b : Eis) (h : Vec Eis) : Poly :=
  visible (C FX.Unitary.W) (C (star FX.Unitary.W)) (C (x:Eis)) (C b) (C (star b)) (C (n:Eis))
    (multiplier n h FX.Unitary.W) (multiplier n (NormGrid.conj h) (star FX.Unitary.W))

theorem deg_test (n x : ℤ) (b : Eis) (h : Vec Eis) : (test n x b h).totalDegree ≤ 12 :=
  (degree_multiplier n h FX.Unitary.W).visible_le
    (degree_multiplier n (NormGrid.conj h) (star FX.Unitary.W)) _ _ _ _ _ _

theorem eval_test (n x : ℤ) (b : Eis) (h : Vec Eis) (u : Fin 6 → ℤ) :
    eval (fun i => (u i : Eis)) (test n x b h) = regular n x b (mul n h (input u)) := by
  rw [test,vm_visible,eval_multiplier,eval_multiplier,regular,conj_mul,pack_conj]
  simp only [eval_C,input]

abbrev SmallGrid := Fin 6 → Fin 13

def seed (u : SmallGrid) : Vec Eis := input (fun i => ((u i).val:ℤ))

theorem sample_grid (f : Poly) (hf : f≠0) (hd : f.totalDegree ≤ 12) :
    ∃ u : SmallGrid, eval (fun i => (((u i).val:ℤ):Eis)) f≠0 := by
  classical
  let E : Fin 13 → Eis := fun i => ((i.val:ℤ):Eis)
  have inj : Function.Injective E := by
    intro i j h
    exact Fin.ext (Nat.cast_injective (Int.cast_injective h))
  let S := Finset.univ.image E
  have hs : S.card=13 := by
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
  by_contra! hz
  apply hf
  refine eq_zero_of_eval_zero_at_prod_finset f (fun _ => S) ?_ ?_
  · intro i
    rw [hs]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree _ i).trans hd)
  · intro x hx
    have he : ∀ i, ∃ j, E j=x i := by
      intro i
      obtain ⟨j,_,h⟩ := Finset.mem_image.mp (hx i)
      exact ⟨j,h⟩
    choose u hu using he
    rw [←show (fun i => E (u i))=x from funext hu]
    exact hz u

theorem choose_visible (n x : ℤ) {b : Eis} (hb : b≠0) {h : Vec Eis}
    (hn : N (n:Eis) h≠0) :
    ∃ u : SmallGrid, regular n x b (mul n h (seed u))≠0 := by
  obtain ⟨v,hv⟩ := transport hn (sample_good n x hb)
  obtain ⟨r,rfl⟩ := input_full v
  rw [←eval_test] at hv
  have ne : test n x b h≠0 := fun he => hv (by rw [he,map_zero])
  obtain ⟨u,hu⟩ := sample_grid _ ne (deg_test n x b h)
  exact ⟨u,by rwa [seed,←eval_test]⟩

#print axioms deg_test
#print axioms eval_test
#print axioms sample_grid
#print axioms choose_visible

end ThreeCubesResearch.NX
