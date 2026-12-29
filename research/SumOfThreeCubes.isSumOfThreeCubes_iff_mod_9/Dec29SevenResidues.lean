import Dec29SevenBox

/-! A rank bound on the number of distinct lifted residues admitting a witness in one Taylor class. -/
namespace ThreeCubesResearch.Seven

open Stride FX.Mesh Finset

variable {N G t g d R L M : ℤ} {S : Finset ℤ}

structure Witness (N G t g d R s : ℤ) where
  m : ℤ
  j : ℤ
  k : ℤ
  u : ℤ
  unit : IsCoprime (N^2) m
  lift : N∣s-t
  taylor : N^2∣u-(g+(s-t)*d)
  first : N^2∣j-s*m
  second : N^2∣k-G*m*u
  size : sz ![G*m,G*j,k]≤ G*R

theorem residue_bound (p : 0< N) (q : 0< G)
    (a : lower (primal N G t g d) L) (b : lower (dual N G t g d) M)
    (w : ∀ s∈S, Nonempty (Witness N G t g d R s))
    (distinct : ∀ x∈S, ∀ y∈S, N^2∣x-y → x=y) :
    S.card≤1 ∨ (S.card:ℤ)*L≤4*(G*R) ∨ (S.card:ℤ)*(N*G*M)≤32*(G*R)^2 ∨
      (S.card:ℤ)*(G^2*N^3)≤384*(G*R)^3 := by
  classical
  let u (s : ℤ) (h : s∈S) := Classical.choice (w s h)
  let f (s : ℤ) := if h : s∈S then ![G*(u s h).m,G*(u s h).j,(u s h).k] else 0
  have inj : Set.InjOn f ↑S := by
    intro x hx y hy e
    change x∈S at hx
    change y∈S at hy
    unfold f at e
    rw [dif_pos hx,dif_pos hy] at e
    have i : (u x hx).m=(u y hy).m := mul_left_cancel₀ q.ne' (congrFun e 0)
    have j : (u x hx).j=(u y hy).j := mul_left_cancel₀ q.ne' (congrFun e 1)
    apply distinct x hx y hy
    apply (u y hy).unit.dvd_of_dvd_mul_right
    have l := (u x hx).first
    rw [i,j] at l
    rw [show (x-y)*(u y hy).m =
      ((u y hy).j-y*(u y hy).m)-((u y hy).j-x*(u y hy).m) by ring]
    exact dvd_sub (u y hy).first l
  have h : inside (primal N G t g d) (G*R) (S.image f) := by
    intro v hv
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hv
    unfold f
    rw [dif_pos hs]
    let t := u s hs
    exact ⟨taylor_point t.lift t.taylor t.first t.second,t.size⟩
  simpa only [card_image_of_injOn inj] using primal_bound p q a b h

#print axioms residue_bound

end ThreeCubesResearch.Seven
