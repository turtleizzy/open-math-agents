import Dec28XSTrim

/-!
For each requested surplus r one may discard a bounded number of
levels in each interval [N,2N]. The bound may depend on r.
-/
namespace ThreeCubesResearch.XS.Sparse

open Finset

variable {S : Set ℕ} {M : ℕ} {n : ℤ} {x y z : Digits}

theorem Bounded.shift (b : Bounded S) (M : ℕ) : Bounded (omitted S M) := by
  obtain ⟨K,hK⟩ := b
  refine ⟨K,fun i => ?_⟩
  refine le_trans ?_ (hK (i+1))
  apply card_le_card_of_injOn (fun j => j+1)
  · intro j hj
    obtain ⟨l,u,s⟩ := in_box.mp hj
    change j+1∈box S (i+1) (2*(i+1))
    exact in_box.mpr ⟨by omega,by omega,s.2⟩
  · exact fun _ _ _ _ e => Nat.succ.inj e

theorem Bounded.outside (b : Bounded S) (M : ℕ) : ∃ j ≥ M, j∉S := by
  obtain ⟨K,hK⟩ := b
  by_contra! h
  let i := max K M
  have sub : Icc i (2*i) ⊆ box S i (2*i) := by
    intro j hj
    obtain ⟨l,u⟩ := mem_Icc.mp hj
    exact in_box.mpr ⟨l,u,h _ ((le_max_right _ _).trans l)⟩
  have e := (card_le_card sub).trans (hK i)
  rw [Nat.card_Icc] at e
  dsimp [i] at e
  omega

theorem jump_palette (x y z : Digits) (S : Set ℕ) (M : ℕ) :
    Palette (omitted S M) (fun j => (jump S x j,jump S y j,jump S z j)) := by
  let I := Icc (-6:ℤ) 6
  refine ⟨I ×ˢ I ×ˢ I,?_⟩
  intro j _
  have mem (u : Digits) : jump S u j ∈ I := mem_Icc.mpr (abs_le.mp (jump_bound _ _ _))
  exact mem_product.mpr ⟨mem x,mem_product.mpr ⟨mem y,mem z⟩⟩

theorem shell_tail (b : Bounded S) (eq : x.point^3+y.point^3+z.point^3=n)
    (tg : ∀ j ≥ M, j∉S → j+1∉S →
      (x.step j:ℤ_[2])*x.lim^2+y.step j*y.lim^2+z.step j*z.lim^2=0) :
    Represented n := by
  by_cases inf : Cofinal (omitted S M)
  · obtain ⟨T,u,N,a,pa,co,ri,same⟩ := rich_tail (b.shift M) (jump_palette x y z S M) inf
    obtain ⟨A,c,mc,fc⟩ := label_trim pa co ri
    let f := fun i : A => i.val.1
    let g := fun i : A => i.val.2.1
    let h := fun i : A => i.val.2.2
    have ex := substitute (x:=x) (S:=S) (M:=M) (c:=c) (f:=f) (T:=T) (N:=N)
      (a:=fun j => (u j).1) (fun j hj => congrArg Prod.fst (fc j hj)) (fun J => (same J).1)
    have ey := substitute (x:=y) (S:=S) (M:=M) (c:=c) (f:=g) (T:=T) (N:=N)
      (a:=fun j => (u j).2.1) (fun j hj => congrArg (fun t : Label => t.2.1) (fc j hj))
      (fun J => (same J).2.1)
    have ez := substitute (x:=z) (S:=S) (M:=M) (c:=c) (f:=h) (T:=T) (N:=N)
      (a:=fun j => (u j).2.2) (fun j hj => congrArg (fun t : Label => t.2.2) (fc j hj))
      (fun J => (same J).2.2)
    exact compose x y z _ _ _ ((a.trim N).independent mc)
      (regular_zero _ _ _) (regular_zero _ _ _) (regular_zero _ _ _)
      ex ey ez (regular_tangent tg) eq
  · unfold Cofinal at inf
    push Not at inf
    obtain ⟨L,hL⟩ := inf
    apply sparse_tail (M:=L+M+1) (S:=∅) (C:=1) ⟨le_rfl,by simp⟩ eq
    intro j hj _ _
    refine tg j (by omega) ?_ ?_
    · intro sj
      exact hL (j-1) (by omega) ⟨by omega,by rwa [Nat.sub_add_cancel (by omega : 1≤j)]⟩
    · exact fun sj => hL j (by omega) ⟨by omega,sj⟩

theorem shell_threshold (x y z : Digits) :
    ∃ r : ℕ, ∀ (n : ℤ) (M : ℕ) (S : Set ℕ), Bounded S →
      (∀ j ≥ M, j∉S → (2:ℤ)^(j+r) ∣ x.val j^3+y.val j^3+z.val j^3-n) →
      Represented n := by
  obtain ⟨r,hr⟩ := threshold x y z
  refine ⟨r,?_⟩
  intro n M S g acc
  have eq : x.point^3+y.point^3+z.point^3=n := by
    suffices h : x.lim^3+y.lim^3+z.lim^3=n by
      have e := congrArg (fun t : ℤ_[2] => (t:ℚ_[2])) h
      simpa [Digits.point] using e
    apply PadicInt.ext_of_toZModPow.mp
    intro k
    obtain ⟨j,hj,ok⟩ := g.outside (max k M)
    obtain ⟨hk,hm⟩ := max_le_iff.mp hj
    have d : (2:ℤ)^k ∣ x.val j^3+y.val j^3+z.val j^3-n :=
      (pow_dvd_pow _ (by omega : k≤j+r)).trans (acc j hm ok)
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2^k)).mpr (by simpa using d)
    simp only [map_add,map_pow,map_intCast,x.read hk,y.read hk,z.read hk]
    push_cast at e
    exact sub_eq_zero.mp e
  apply shell_tail (M:=max M r) g eq
  intro j hj sj sk
  obtain ⟨hm,hk⟩ := max_le_iff.mp hj
  have d := acc (j+1) (by omega) sk
  rw [x.next,y.next,z.next] at d
  have dvd := tangent_dvd _ _ _ _ _ _ n hk (acc j hm sj) d
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2^r)).mpr (by simpa using dvd)
  apply hr j
  simp only [map_mul,map_add,map_pow,map_intCast,map_ofNat,x.read hk,y.read hk,z.read hk]
  push_cast at e
  exact e

theorem exact_iff_annuli (n : ℤ) :
    (∃ a b c : ℤ, n=a^3+b^3+c^3) ↔
    ∃ x y z : Short, ∀ r : ℕ, ∃ (S : Set ℕ) (M : ℕ), Bounded S ∧
      ∀ j ≥ M, j∉S → Precise n x y z j r := by
  constructor
  · intro h
    obtain ⟨x,y,z,acc⟩ := (exact_iff_short n).mp h
    refine ⟨x,y,z,fun r => ?_⟩
    obtain ⟨M,hd⟩ := acc r
    exact ⟨∅,M,⟨0,fun _ => by simp [box]⟩,fun j hj _ => hd j hj⟩
  · rintro ⟨x,y,z,h⟩
    obtain ⟨r,hr⟩ := shell_threshold x.toDigits y.toDigits z.toDigits
    obtain ⟨S,M,g,acc⟩ := h r
    obtain ⟨a,b,c,e⟩ := hr n M S g acc
    exact ⟨a,b,c,e.symm⟩

#print axioms shell_tail
#print axioms shell_threshold
#print axioms exact_iff_annuli
end ThreeCubesResearch.XS.Sparse
