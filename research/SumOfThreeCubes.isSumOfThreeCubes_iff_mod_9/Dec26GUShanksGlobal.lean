import Dec26GUShanksBridge
import FormalConjectures.Wikipedia.SumOfThreeCubes

/-! A supply of integral cyclic cubics at a fixed multiple of each admissible level. -/
namespace ThreeCubesResearch.GUShanks
open GURec SumOfThreeCubes

structure Supply (n d g R L m : ℤ) : Prop where
  multiplier : 0<d
  size : 6≤g
  ordered : g^2<R
  growing : R<L
  pair : IsCoprime R g
  top : IsCoprime R n
  bottom : IsCoprime g (n*d^3)
  level : L*R*g=d^3*R^3+g^3+n
  norm : value (d*g) (d^2*R) L=d^3*n
  degree : Irreducible (pol (↑(d*g:ℤ):ℚ) (↑(d^2*R:ℤ):ℚ) L).toPoly
  positive : 0<D (d*g) (d^2*R) L
  discriminant : (pol (d*g) (d^2*R) L).discr=
    ((d*g-d^2*R)*D (d*g) (d^2*R) L)^2
  gap : (2*L-3*(d*g))^2-4*D (d*g) (d^2*R) L=9*d^2*m
  remainder : g*3*m=4*(n-(g-d*R)^3)-g^3
  large : g^2 < m
  two : m%8=1
  three : m%3=1 ∨ m%27=9
  square : IsSquare m ↔ Slice n g (d*R)
  factors : Factors (d*g) (d^2*R) L ↔ Slice n g (d*R)

variable {n d g R L m w : ℤ} {j : ℕ} {p : State ℤ}

private theorem sizes (h : L*R*g=d^3*R^3+g^3+n) (hd : 0<d)
    (hg : 6≤g) (hn : |n|<g) (ho : g^2<R) :
    g<R ∧ R<L ∧ d*g≠d^2*R ∧ 3*g^2<J g (d*R) R L := by
  have rg : 3*g<R := by nlinarith
  have rp : 0<R := by omega
  have gp : 0<g := by omega
  have dr : R≤d*R := le_mul_of_one_le_left rp.le (by omega)
  have rl : R<L := by
    have t : R^3≤d^3*R^3 :=
      le_mul_of_one_le_left (by positivity)
        (one_le_pow₀ (show 1≤d by omega))
    have t' : g<g^3 := by
      nlinarith [mul_pos gp (show 0<g^2-1 by nlinarith)]
    have v : 0<g^3+n := by linarith [neg_le_abs n]
    have lo : R*R*g<R^3 := by
      nlinarith only [mul_lt_mul_of_pos_left (show g<R by omega) (sq_pos_of_pos rp)]
    apply lt_of_mul_lt_mul_right _ gp.le
    apply lt_of_mul_lt_mul_right _ rp.le
    nlinarith
  have ne : d*g≠d^2*R := by
    rw [sq,mul_assoc]
    exact ne_of_lt (mul_lt_mul_of_pos_left (by omega) hd)
  refine ⟨by omega,rl,ne,?_⟩
  have cu : (2*g)^3 ≤ (d*R-g)^3 := pow_le_pow_left₀ (by omega) (by omega) 3
  have big : g<g^3 := by
    nlinarith [mul_pos gp (show 0<g^2-1 by nlinarith)]
  apply lt_of_mul_lt_mul_left _ gp.le
  nlinarith [original h,neg_le_abs n]

theorem supply_of {g : ℤ} (hn : n≠0) (hd : 0<d) (hg : 6≤g) (hi : |n|<g)
    (hl : 3*|d^3*n|<g) (level : L*R*g=d^3*R^3+g^3+n) (ord : g^2<R)
    (pair : IsCoprime R g) (left : IsCoprime R n) (right : IsCoprime g (n*d^3))
    (ht : J g (d*R) R L ≡ 3 [ZMOD 9] ∨ J g (d*R) R L ≡ 27 [ZMOD 81])
    (hw : J g (d*R) R L ≡ 3 [ZMOD 8]) : ∃ m : ℤ, Supply n d g R L m := by
  obtain ⟨rg,rl,ne,jl⟩ := sizes level hd hg hi ord
  unfold Int.ModEq at ht hw
  obtain ⟨m,hm⟩ : (3:ℤ)∣J g (d*R) R L := by omega
  have he := scaled level
  have pos : 0<D (d*g) (d^2*R) L := by
    unfold D
    have e := positive_form (d*g) (d^2*R) L
    nlinarith [sq_nonneg (2*L-3*(d*g+d^2*R)),sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
  have irr := irreducible
    (show value (d*g) (d^2*R) L≠0 by rw [he];exact mul_ne_zero (pow_ne_zero 3 hd.ne') hn)
    ne (by rw [he]; exact hl.trans_le ((rg.trans rl).le.trans (le_abs_self L)))
  have id := original level
  rw [hm] at id
  refine ⟨m,hd,hg,ord,rl,pair,left,right,level,he,irr,pos,
    discr _ _ _,?_,by linear_combination id,by omega,by omega,by omega,?_,
    (factors_iff level (by omega) hd.ne').symm⟩
  · rw [delta,hm]
    ring
  rw [slice_square level (by omega),hm]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x,by rw [hx];ring⟩
  rintro ⟨x,hx⟩
  exact ⟨x,by nlinarith⟩

theorem Row.supply (o : Row n d w j p R L) (h : Choice n d w) (hn : n≠0)
    (hi : |n|<p.x) (hl : 3*|d^3*n|<p.x) : ∃ m : ℤ, Supply n d p.x R L m := by
  have hg : 6≤p.x := by have l := o.large; unfold depth at l; omega
  exact supply_of hn h.1 hg hi hl o.level o.square o.prim o.left o.right (o.ternary h)
    (o.dyadic h)

theorem supply (hn : n≠0) (ha : n%9=0 ∨ n%9=1 ∨ n%9=2 ∨ n%9=6) :
    ∃ d : ℤ, ∀ H : ℤ, ∃ g R L m : ℤ, H<g ∧ Supply n d g R L m := by
  obtain ⟨d,w,h⟩ := choose ha
  refine ⟨d,?_⟩
  intro H
  let j := (|n|+3*|d^3*n|+|H|).natAbs
  obtain ⟨p,R,L,o⟩ := rows hn h.1 h.use j
  have lo : |n|+3*|d^3*n|+|H|<p.x := by
    have e := o.large
    unfold depth j at e
    push_cast at e
    have h1 := abs_nonneg n
    have h2 := abs_nonneg (d^3*n)
    have h3 := abs_nonneg H
    have h4 := le_abs_self (|n|+3*|d^3*n|+|H|)
    omega
  have h1 := abs_nonneg n
  have h2 := abs_nonneg (d^3*n)
  have h3 := abs_nonneg H
  have h4 := le_abs_self H
  obtain ⟨m,s⟩ := o.supply h hn (by omega) (by omega)
  exact ⟨p.x,R,L,m,by omega,s⟩

theorem universal (hn : n≠0) (ha : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) :
    ∃ N d : ℤ, (n=N ∨ n= -N) ∧
      ∀ H : ℤ, ∃ g R L m : ℤ, H<g ∧ Supply N d g R L m := by
  unfold Int.ModEq at ha
  by_cases h : n%9=0 ∨ n%9=1 ∨ n%9=2 ∨ n%9=6
  · obtain ⟨d,hd⟩ := supply hn h
    exact ⟨n,d,.inl rfl,hd⟩
  obtain ⟨d,hd⟩ := supply (neg_ne_zero.mpr hn) (by omega)
  exact ⟨-n,d,.inr (by ring),hd⟩

theorem Supply.output {N : ℤ} (o : Supply N d g R L m) (h : n=N ∨ n= -N)
    (a : IsSquare m ∨ Factors (d*g) (d^2*R) L) : IsSumOfThreeCubes n := by
  obtain ⟨x,y,_,e⟩ : Slice N g (d*R) := a.elim o.square.mp o.factors.mp
  rcases h with rfl|rfl
  · exact ⟨x,y,_,e.symm⟩
  exact ⟨-x,-y,-(g-d*R),by linear_combination e⟩

#print axioms universal
#print axioms Supply.output
end ThreeCubesResearch.GUShanks
