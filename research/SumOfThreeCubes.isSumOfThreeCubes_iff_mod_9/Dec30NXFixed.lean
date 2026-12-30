import Dec30NXChoices

/-! Fixed pair sums and either sign of a cube-root-sized displacement. -/

namespace ThreeCubesResearch.NX
open MarkedShift

set_option maxHeartbeats 2000000

namespace FixedPair

structure Small (n x₀ c A j : ℤ) : Prop where
  row : Dec27GE.Row n x₀ c (A^2-4*j)
  output : ∃ y z : ℤ, y+z=c ∧ y-z=A ∧ x₀^3+y^3+z^3=n+3*c*j
  near : |j|^3 ≤ 210000^3*A
  gap : 4*|j| < A

variable {n x₀ c A d l s w j σ Z : ℤ}

theorem Small.flip (h : Small n x₀ c A j) : Small (-n) (-x₀) (-c) A j := by
  obtain ⟨y,z,e,f,g⟩ := h.output
  exact ⟨⟨by simpa using h.row.1,by linear_combination -h.row.2⟩,
    ⟨-z,-y,by omega,by omega,by linear_combination -g⟩,h.near,h.gap⟩

theorem Choice.short (h : Choice n d l) (hs : σ^2=1) (Z : ℤ) :
    ∃ x₁ A₁ j₁, Z<A₁ ∧ Z<σ*j₁ ∧ 0<σ*j₁ ∧ Small n x₁ (2*d) A₁ j₁ := by
  have hm : (-σ)^2=1 := by rw [neg_sq,hs]
  obtain ⟨s,w,sz,i,p⟩ := signed_solution hm (max (max 1000 |n|) Z)
  obtain ⟨j,e⟩ := h.div s
  obtain ⟨r,k⟩ := h.linear hm (by omega) (by omega) e
  rw [neg_neg] at r k
  obtain ⟨y,_,ey,rr,sol⟩ := row p e
  have eq : y=j := by omega
  subst y
  let v := -σ*s
  have g : 1000<v := by unfold v;omega
  have zz : Z<v := by unfold v;omega
  have a : 0<σ*j := by omega
  have b : |j|=σ*j := by
    have q : (σ*j)^2=j^2 := by rw [mul_pow,hs,one_mul]
    nlinarith [sq_abs j,abs_nonneg j]
  have hi := h.growth hm (by omega) i p
  have lo : v ≤ v^3 := le_self_pow₀ (by omega) (by decide)
  have ex : 4*|j| < H d l s w := by
    have bb : 840000*v < v^3 := by
      nlinarith [mul_lt_mul_of_pos_right (show 840000<v^2 by nlinarith) (show 0<v by omega)]
    unfold v at bb
    omega
  refine ⟨x d l s,H d l s w,j,by omega,by omega,a,rr,sol,?_,ex⟩
  have f := pow_le_pow_left₀ a.le k 3
  rw [mul_pow (210000:ℤ) (-σ*s)] at f
  rw [b]
  exact f.trans (mul_le_mul_of_nonneg_left hi (by norm_num))

theorem fixed (hn : ¬3∣n ∨ 9∣n) :
    ∃ c₁ : ℤ, (c₁=2 ∨ c₁= -2 ∨ c₁=6) ∧
      ∀ σ Z : ℤ, σ^2=1 → ∃ x₁ A₁ j₁, Z<A₁ ∧ Z<σ*j₁ ∧ 0<σ*j₁ ∧
        Small n x₁ c₁ A₁ j₁ := by
  by_cases hz : n%3=2 ∨ 9∣n
  · obtain ⟨d,l,h⟩ := choices hz
    have ds := h.dval
    exact ⟨2*d,by omega,fun _ Z hs => h.short hs Z⟩
  obtain ⟨d,l,h⟩ := choices (n:= -n) (by omega)
  have f := h.div 0
  have g : d=1 := by
    rcases h.dval with u|u
    · exact u
    unfold offset at f
    rw [u] at f
    rcases h.lval with a|a <;> rw [a] at f <;> norm_num at f <;> omega
  refine ⟨-(2*d),by omega,fun _ Z hs => ?_⟩
  obtain ⟨x₁,A₁,j₁,lt,r,p,u⟩ := h.short hs Z
  have a := u.flip
  rw [neg_neg] at a
  exact ⟨_,_,_,lt,r,p,a⟩

#print axioms Small.flip
#print axioms Choice.short
#print axioms fixed

end FixedPair

end ThreeCubesResearch.NX
