import Dec28CubeChoose
import Dec28CubeLocal
import Dec28CubeHeight

/-! A large coprime cube divisor with locally soluble binary residual on every nonzero admissible level. -/
namespace ThreeCubesResearch.CubeFactor

open SumOfThreeCubes

variable {n m v : ℤ}

theorem sign (hn : n≠0) (hm : 0 < m) (hv : n*m=3*v) :
    let u := seed n m
    n*leading u v<0 ∧ m < factor u := by
  let u := seed n m
  have hh : 0 < n^2 := sq_pos_of_ne_zero hn
  have hi : m ≤ u := by
    change m ≤ 27*n^2*m^3
    have hs : 1 ≤ m := hm
    have hy : 1≤27*n^2 := by omega
    exact le_trans (le_self_pow₀ hs (by decide : 3≠0))
      (le_mul_of_one_le_left (by positivity) hy)
  have hu : 1 ≤ u := by omega
  refine ⟨?_,lt_of_le_of_lt hi (factor_bound hu).1⟩
  have he : 0 < n*v := by
    have hh' := mul_pos hh hm
    have : n^2*m=3*(n*v) := by linear_combination n*hv
    omega
  have hg := (grown_bound hu).1
  have hp : 0 < P (grown u) := by unfold P;nlinarith [sq_nonneg (grown u)]
  have hx : expandRoot u<0 := by have h := (expanded_bound hu).1;omega
  change n*leading u v < 0
  unfold leading
  rw [←mul_assoc,←mul_assoc]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg he hx) hp

structure Large (n x d r : ℤ) : Prop where
  identity : n=x^3+d^3*r
  opposite : n*x<0
  cop : IsCoprime d (42*n)
  size : |x|^57 ≤ bound n * d^119
  pair : LocalPair r

theorem family (hn : n≠0) (ha : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) :
    ∃ b : ℤ, 0≤b ∧ ∀ t : ℤ, 0<t →
      let m := b+126*t
      let u := seed n m
      ∃ v r : ℤ, n*m=3*v ∧ m < factor u ∧ Large n (leading u v) (factor u) r := by
  obtain ⟨b,hb,h⟩ := progression ha
  refine ⟨b,hb,?_⟩
  intro t ht
  obtain ⟨h2,h9,h7⟩ := h t
  obtain ⟨v,r,hv,hr,h9',h7',hc⟩ := supply h2 h9 h7
  have hm : 0<b+126*t := by omega
  obtain ⟨hx,hd⟩ := sign hn hm hv
  have hu : 1 ≤ seed n (b+126*t) := by
    have he : 0 < seed n (b+126*t) := by unfold seed; positivity
    omega
  exact ⟨v,r,hv,hd,hr,hx,hc,height hv hu,local_pair h9' h7'⟩

theorem arbitrarily_large (hn : n≠0) (ha : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]))
    (N : ℕ) : ∃ x d r : ℤ, N<d ∧ Large n x d r := by
  obtain ⟨b,hb,h⟩ := family hn ha
  obtain ⟨v,r,_,hd,hv⟩ := h (N+1) (by omega)
  refine ⟨_,_,_,?_,hv⟩
  omega

theorem Large.clear {x d r : ℤ} (h : Large n x d r)
    {a y z : ℤ} (ha : a ∣ d) (e : a^3*r=y^3+z^3) :
    IsSumOfThreeCubes n := by
  obtain ⟨b,hb⟩ := ha
  refine ⟨x,b*y,b*z,?_⟩
  rw [h.identity,hb]
  linear_combination b^3*e

#print axioms family
#print axioms arbitrarily_large
#print axioms Large.clear

end ThreeCubesResearch.CubeFactor
