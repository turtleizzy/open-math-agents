import Dec30SCritTail

/-! Counting a finite set through separated integer values of a form
and a uniform bound for the size of each fiber. -/
namespace ThreeCubesResearch.SCrit

open Stride FX.Mesh Finset
variable {X : Finset Vec} {f : Vec → ℤ} {H d a b : ℤ}
  {u v : Vec} {i : Fin 3}

theorem along_line (nu : u ≠ 0) (hi : |u i| = sz u) (e : cross u v = 0) :
    |v i| = sz v := by
  apply le_antisymm (coord _ _)
  apply bound
  intro j
  apply le_of_mul_le_mul_left _ (sz_pos nu)
  rw [← hi,← abs_mul,cross_coord e,abs_mul]
  exact mul_le_mul_of_nonneg_right ((coord _ _).trans_eq hi.symm) (abs_nonneg _)

theorem bin_size (h : 0 < H) (e : a/H = b/H) : |a-b| < H := by
  have p := Int.ediv_mul_le a h.ne'
  have t := Int.lt_ediv_add_one_mul_self a h
  have w := Int.ediv_mul_le b h.ne'
  have f := Int.lt_ediv_add_one_mul_self b h
  rw [e] at p t
  apply abs_lt.mpr
  constructor <;> linarith

theorem separated (pd : 0 < d) (ph : 0 ≤ H)
    (size : ∀ x ∈ X, ∀ y ∈ X, |f x-f y| ≤ H)
    (apart : ∀ x ∈ X, ∀ y ∈ X, f x ≠ f y → d ≤ |f x-f y|) :
    (#(X.image f):ℤ) * d ≤ H+d := by
  rcases X.eq_empty_or_nonempty with rfl|h
  · simp; omega
  obtain ⟨z,hz,lo⟩ := X.exists_min_image f h
  let g := fun y : ℤ => ((y-f z)/d).toNat
  have test (y : ℤ) (hy : y ∈ X.image f) : 0 ≤ (y-f z)/d ∧ (y-f z)/d ≤ H/d := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact ⟨Int.ediv_nonneg (sub_nonneg.mpr (lo x hx)) pd.le,
        Int.ediv_le_ediv pd ((abs_le.mp (size x hx z hz)).2)⟩
  have card : #(X.image f) ≤ #(range ((H/d).toNat+1)) := by
    apply card_le_card_of_injOn g
    · intro y hy
      obtain ⟨_,s⟩ := test y hy
      exact mem_range.mpr (by unfold g; omega)
    intro y hy w hw eq
    have yy := (test y hy).1
    have ww := (test w hw).1
    unfold g at eq
    have t := bin_size (a:=y-f z) (b:=w-f z) pd (by omega)
    rw [sub_sub_sub_cancel_right] at t
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨x',hx',rfl⟩ := mem_image.mp hw
    by_contra ne
    exact t.not_ge (apart x hx x' hx' ne)
  rw [card_range] at card
  have k : (#(X.image f):ℤ) ≤ H/d+1 := by
    have := Int.ediv_nonneg ph pd.le
    omega
  linarith [mul_le_mul_of_nonneg_right k pd.le,Int.ediv_mul_le H pd.ne']

theorem fibers (pd : 0 < d) (ph : 0 ≤ H) (pb : 0 ≤ b)
    (size : ∀ x ∈ X, ∀ y ∈ X, |f x-f y| ≤ H)
    (apart : ∀ x ∈ X, ∀ y ∈ X, f x ≠ f y → d ≤ |f x-f y|)
    (each : ∀ z : ℤ, (#{x ∈ X | f x=z}:ℤ) * a ≤ b) :
    (#X:ℤ) * (d*a) ≤ (H+d)*b := by
  have t : (#X : ℤ) * a ≤ (#(X.image f):ℤ)*b := by
    rw [card_eq_sum_card_image f X, Nat.cast_sum,sum_mul]
    apply le_trans (sum_le_sum (fun z _ => each z))
    rw [sum_const,nsmul_eq_mul]
  calc
    _ = (#X:ℤ) * a * d := by ring
    _ ≤ (#(X.image f):ℤ)*b*d := mul_le_mul_of_nonneg_right t pd.le
    _ = (#(X.image f):ℤ)*d*b := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (separated pd ph size apart) pb

#print axioms along_line
#print axioms bin_size
#print axioms separated
#print axioms fibers

end ThreeCubesResearch.SCrit
