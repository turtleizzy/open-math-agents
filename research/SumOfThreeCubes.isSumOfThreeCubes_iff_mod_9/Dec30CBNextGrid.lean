import Dec30CBNextThree

/-! The primitive toric grid after removing denominator cubes, without a totient condition on the level. -/

namespace ThreeCubesResearch.Bridge

open NX.Toric NX.Toric.Six

set_option maxHeartbeats 2500000

namespace Extract

variable {s t m n u v x y : ℤ}

/-- A primitive rational representation on the conic z² + 2xy = 0. -/
structure Source (s t m n : ℤ) : Prop where
  odd : s%2=1
  one : s%3=1
  two : t%3=1
  prim : IsCoprime s t
  eqn : sextic s t=m^3*n

theorem Source.relative (i : Source s t m n) :
    IsCoprime s (sextic s t) ∧ IsCoprime (2*t^3) (sextic s t) := by
  have p : IsCoprime s 2 := ⟨1,-(s/2),by have := i.odd;omega⟩
  have q : IsCoprime s (2*t^3) := p.mul_right i.prim.pow_right
  constructor
  · rw [show sextic s t= -2*(2*t^3)^2+(s^5-8*s^2*t^3)*s by unfold sextic;ring]
    exact (p.neg_right.mul_right q.pow_right).add_mul_right_right _
  rw [show sextic s t= s^6+(-4*s^3-4*t^3)*(2*t^3) by unfold sextic;ring]
  exact q.symm.pow_right.add_mul_right_right _

theorem Source.extract (i : Source s t m n) :
    ∃ u v x y : ℤ, Break (s^3-4*t^3) (2*t^3) u v x y ∧
      (N x y=n ∨ N x y= -n) := by
  have nz : m≠0 := by
    intro z
    have h := residue i.one i.two
    rw [i.eqn,z] at h
    norm_num at h
  have j : m ∣ sextic s t := ⟨m^2*n,by linear_combination i.eqn⟩
  obtain ⟨u,v,x,y,h,k⟩ := strip nz (i.relative.2.of_isCoprime_of_dvd_right j)
    ((as_norm s t).symm.trans i.eqn)
  exact ⟨u,v,x,y,h,k.imp And.right And.right⟩

theorem Source.seed (i : Source s t m n) :
    ∃ w x y : ℤ, w%9=4 ∧ (n=3*w ∨ n= -(3*w)) ∧
      Mixed (3*w) (A x y) (B y) (C x y) (D x y) ∧
      Full (3*w) (A x y) (B y) (C x y) (D x y) := by
  obtain ⟨u,v,x,y,h,k⟩ := i.extract
  obtain ⟨z,j,l,o⟩ := h.conditions i.one i.two
  let w := N x y/3
  have e : N x y = 3*w := by unfold w;omega
  have q : w%9=4 := by unfold w;omega
  have wp : IsCoprime 3 w := ⟨-(w/3),1,by omega⟩
  have dw : w ∣ sextic s t := ⟨3*(N u v)^3,by rw [h.norm,e];ring⟩
  obtain ⟨c,a,b,f⟩ := h.away e wp (i.relative.1.of_isCoprime_of_dvd_right dw)
    (i.relative.2.of_isCoprime_of_dvd_right dw)
  have row : Row (3*w) (A x y) (B y) (C x y) (D x y) := by
    constructor
    · unfold N at e
      unfold A B C
      linear_combination e
    unfold A B C D
    ring
  have ai : A x y≠0 := by omega
  have bi : B y≠0 := by omega
  have ci : C x y≠0 := by omega
  have di : D x y≠0 := by
    intro t
    have r := row.cube
    rw [t,zero_pow (by decide : (3:ℕ)≠0)] at r
    exact mul_ne_zero (mul_ne_zero ai bi) ci r
  have g : C x y*D x y<0 := by
    rw [show C x y= -2*D x y by unfold C D;ring]
    nlinarith [sq_pos_of_ne_zero di]
  have ca : IsCoprime (A x y) 3 := by
    obtain ⟨d,r⟩ := j
    exact ⟨1,-3*d,by linear_combination r⟩
  obtain ⟨r,t,y₀⟩ := ca.mul_right c
  exact ⟨w,x,y,q,by omega,⟨row,⟨r+t,t,t,by linear_combination y₀+t*row.level⟩,di,g⟩,
    ⟨ai,(three j).crt a wp⟩,⟨bi,(three l).crt b wp⟩,ci,(three o).crt f wp⟩

theorem Source.grid (i : Source s t m n) :
    Grid n (Full (3*n)) ∧ ∀ bad : Finset ℚ,
      Grid n (fun a b c d => Full (3*n) a b c d ∧ Free bad a c) := by
  obtain ⟨w,x,y,k,e,p,q⟩ := i.seed
  rw [← scale_one] at q ⊢
  have f := q.tripled (dvd_mul_right _ _)
  rcases e with rfl|rfl
  · exact local_grid_of (by omega) p f
  exact local_grid_of (by omega) p.minus (by rw [mul_neg];exact f.minus)

#print Source
#check Source.seed
#check Source.grid
#print axioms Source.seed
#print axioms Source.grid

end Extract

end ThreeCubesResearch.Bridge
