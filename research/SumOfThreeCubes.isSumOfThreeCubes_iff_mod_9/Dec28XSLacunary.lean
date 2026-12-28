import Dec28XSPalette

/-!
Exact integral recovery allowing infinitely many omitted dyadic levels.
-/
namespace ThreeCubesResearch.XS.Sparse

variable {C M : ℕ} {S : Set ℕ} {n : ℤ} {x y z : Digits}

theorem sparse_tail (g : Gap S C) (eq : x.point^3+y.point^3+z.point^3=n)
    (tg : ∀ j ≥ M, j∉S → j+1∉S →
      (x.step j:ℤ_[2])*x.lim^2+y.step j*y.lim^2+z.step j*z.lim^2=0) :
    Represented n := by
  by_cases inf : ∀ L : ℕ, ∃ j ≥ L, j+1∈S
  · obtain ⟨L,hl,T,c,hc,w⟩ := jump_labels S x y z inf M
    let f := fun i : T => i.val.1
    let b := fun i : T => i.val.2.1
    let h := fun i : T => i.val.2.2
    have ex := combined (x:=x) (c:=c) (f:=f) (S:=S) (M:=L) (fun j hj =>
      congrArg Prod.fst (w j hj))
    have ey := combined (x:=y) (c:=c) (f:=b) (S:=S) (M:=L) (fun j hj =>
      congrArg (fun t : Label => t.2.1) (w j hj))
    have ez := combined (x:=z) (c:=c) (f:=h) (S:=S) (M:=L) (fun j hj =>
      congrArg (fun t : Label => t.2.2) (w j hj))
    exact compose x y z _ _ _ (independent (g.shift L) hc)
      (regular_zero _ _ _) (regular_zero _ _ _) (regular_zero _ _ _)
      ex ey ez (regular_tangent (fun j hj => tg j (hl.trans hj))) eq
  · push Not at inf
    obtain ⟨L,hL⟩ := inf
    let K := max (L+1) M
    let d := regular ∅ K x
    let e := regular ∅ K y
    let l := regular ∅ K z
    have none (j : ℕ) (hj : K≤j) : j∉S := by
      simpa only [Nat.sub_add_cancel (show 1≤j by dsimp [K] at hj; omega)]
        using hL (j-1) (by dsimp [K] at hj; omega)
    let c : ℕ → Unit := fun _ => ()
    let f : Unit → ℤ := fun _ => 0
    let α : Empty → ℚ_[2] := fun _ => 0
    let F : Empty → ℤ := fun _ => 0
    have ex (a : Digits) : a.point=origin (before ∅ a K) F α+
        (regular ∅ K a).point := by
      have b := combined (x:=a) (c:=c) (f:=f) (S:=∅) (M:=K) (by simp [omitted])
      simpa [origin,f] using b
    have ind : AlgebraicIndependent ℚ α := algebraicIndependent_empty_type
    exact compose x y z d e l ind (regular_zero _ _ _) (regular_zero _ _ _) (regular_zero _ _ _)
      (ex x) (ex y) (ex z)
      (regular_tangent (fun j hj _ _ => tg j ((le_max_right _ _).trans hj) (none j hj)
        (hL j (by dsimp [K] at hj; omega)))) eq

theorem lacunary (g : Gap S C) (acc : Apart x y z n S) : Represented n := by
  obtain ⟨M,hM⟩ := acc.tangent
  exact sparse_tail g (acc.value g) hM

theorem exact_iff_lacunary (n : ℤ) (g : Gap S C) :
    (∃ a b c : ℤ, n=a^3+b^3+c^3) ↔
    ∃ x y z : Short, ∀ r : ℕ, ∃ M : ℕ, ∀ j ≥ M, j∉S → Precise n x y z j r := by
  constructor
  · intro h
    obtain ⟨x,y,z,acc⟩ := (exact_iff_short n).mp h
    refine ⟨x,y,z,fun r => ?_⟩
    obtain ⟨M,hd⟩ := acc r
    exact ⟨M,fun j hj _ => hd j hj⟩
  · rintro ⟨x,y,z,h⟩
    obtain ⟨a,b,c,e⟩ := lacunary (x:=x.toDigits) (y:=y.toDigits) (z:=z.toDigits) g h
    exact ⟨a,b,c,e.symm⟩

#print axioms sparse_tail
#print axioms exact_iff_lacunary
end ThreeCubesResearch.XS.Sparse
