import Dec30CBTurnBase

/-! A bounded criterion for the entire conic of slope minus one half. -/

namespace ThreeCubesResearch.Bridge

open NX.Toric NX.Toric.Six Turn

set_option maxHeartbeats 2500000

namespace Tune

section Unit

variable {w x y t : ℤ}

/-- Primitive norms with two specified unit cube classes. -/
structure Ready (w x y : ℤ) : Prop where
  pair : Pair w x y
  odd : w%2=1
  first : CubeMod w (x+2*y)
  second : CubeMod w (4*y)

theorem cancel (c : IsCoprime t w) (h : CubeMod w t) (g : CubeMod w (t*x)) :
    CubeMod w x := by
  obtain ⟨a,b,e⟩ := c
  have q : t*a≡1 [ZMOD w] := Int.modEq_of_dvd ⟨b,by linear_combination -e⟩
  apply ((h.invert q).times g).change
  rw [show a*(t*x)=t*a*x by ring]
  simpa using q.mul_right x

theorem unsq (c : IsCoprime x w) (h : CubeMod w (x^2)) : CubeMod w x := by
  obtain ⟨a,b,e⟩ := c
  exact h.unsquare (y:=a) (Int.modEq_of_dvd ⟨b,by linear_combination -e⟩)

theorem Ready.units (p : Ready w x y) : IsCoprime (x+2*y) w ∧ IsCoprime (4*y) w := by
  obtain ⟨a,-,c⟩ := p.pair.coprime p.odd
  have i := a.of_isCoprime_of_dvd_left (show x+2*y∣A x y from dvd_pow_self _ (by decide))
  have j := c.of_isCoprime_of_dvd_left (show 4*y∣C x y from ⟨-(x+2*y),by unfold C;ring⟩)
  exact ⟨i,j⟩

theorem Ready.next (p : Ready w x y) : Ready w (X x y) (Y x y) := by
  have e := p.pair.e
  unfold N at e
  refine ⟨p.pair.next,p.odd,?_,?_⟩
  · apply cancel p.units.2.pow_left p.second.square
    apply CubeMod.change (show CubeMod w ((2*(x+2*y))^3) from ⟨_,.refl _⟩)
    exact Int.modEq_of_dvd ⟨-24*(x+6*y),by unfold Six.X Six.Y;linear_combination -8*(x+6*y)*e⟩
  apply cancel p.units.2 p.second
  apply CubeMod.change ((show CubeMod w (2^3) from ⟨2,.refl _⟩).times p.first.square)
  exact Int.modEq_of_dvd ⟨-24,by unfold Six.Y;linear_combination -8*e⟩

theorem Ready.flip (p : Ready w x y) : Ready w (-x) y := by
  have e := p.pair.e
  unfold N at e
  refine ⟨⟨by unfold N;linear_combination e,p.pair.p.neg_left⟩,p.odd,?_,p.second⟩
  apply cancel p.units.1 p.first
  apply cancel (p.units.2.of_mul_left_left.of_isCoprime_of_dvd_left
    (show 2∣4 by decide)).pow_left (show CubeMod w (2^3) from ⟨2,.refl _⟩)
  apply CubeMod.change p.second.square.minus
  exact Int.modEq_of_dvd ⟨-24,by linear_combination -8*e⟩

theorem Ready.neg (p : Ready w x y) : Ready w (-x) (-y) := by
  exact ⟨⟨by simpa [N] using p.pair.e,p.pair.p.neg_left.neg_right⟩,p.odd,
    by rw [show -x+2*(-y)= -(x+2*y) by ring];exact p.first.minus,
    by rw [mul_neg];exact p.second.minus⟩

theorem Ready.pos (p : Ready w x y) : Ready w |x| |y| := by
  rcases le_or_gt x 0 with h|h <;> rcases le_or_gt y 0 with i|i
  · rw [abs_of_nonpos h,abs_of_nonpos i];exact p.neg
  · rw [abs_of_nonpos h,abs_of_pos i];exact p.flip
  · rw [abs_of_pos h,abs_of_nonpos i];simpa using p.flip.neg
  rw [abs_of_pos h,abs_of_pos i];exact p

#print axioms Ready.next
#print axioms Ready.pos

end Unit

section Bound

variable {w x y n : ℤ}

def Seed (w : ℤ) : Prop :=
  ∃ a b c d, Mixed (3*w) a b c d ∧ 2*d+c=0 ∧ Full (3*w) a b c d

def Box (w : ℤ) : Prop :=
  ∃ x y : ℤ, 0≤x ∧ 0≤y ∧ x^2≤12*|w| ∧ 2*y^2≤3*|w| ∧ Ready w x y

theorem Ready.reduce (p : Ready w x y) : Box w := by
  classical
  have s : ∃ k : ℕ, ∃ i j : ℤ, 0 ≤ i ∧ 0 ≤ j ∧ j=k ∧ Ready w i j :=
    ⟨y.natAbs,|x|,|y|,abs_nonneg _,abs_nonneg _,by simp,p.pos⟩
  obtain ⟨a,b,u,v,e,h⟩ := Nat.find_spec s
  have t := h.pair.e
  unfold N at t
  have l := le_abs_self w
  have m := neg_le_abs w
  have bound : 2*b^2≤3*|w| := by
    by_contra! g
    have i : 2*b<a := by nlinarith
    have j : a<3*b := by nlinarith
    have d := h.flip.next.pos
    have z := Nat.find_min' s (m:=(Six.Y (-a) b).natAbs)
      ⟨|Six.X (-a) b|,|Six.Y (-a) b|,abs_nonneg _,abs_nonneg _,by simp,d⟩
    unfold Six.Y at z
    omega
  exact ⟨a,b,u,v,by linarith,bound,h⟩

theorem Ready.align (p : Ready w x y) (h : w%9=4) :
    ∃ f g : ℤ, Ready w f g ∧ good f g := by
  have e := p.pair.e
  unfold N at e
  have n : (3*w:ℤ)≡12 [ZMOD 27] := by unfold Int.ModEq;norm_num;omega
  have q := (ZMod.intCast_eq_intCast_iff _ _ _).mpr n
  rw [←e] at q
  push_cast at q
  rcases table x y q with v|v|v
  · exact ⟨x,y,p,v⟩
  · exact ⟨_,_,p.next,by unfold Six.X Six.Y;push_cast;exact v⟩
  refine ⟨_,_,p.next.next,?_⟩
  rw [show Six.X (Six.X x y) (Six.Y x y)=49*x+120*y by unfold Six.X Six.Y;ring,
    show Six.Y (Six.X x y) (Six.Y x y)=20*x+49*y by unfold Six.X Six.Y;ring]
  push_cast
  exact v

#print axioms Ready.reduce
#print axioms Ready.align

end Bound

section Seed

variable {w x y n : ℤ}

theorem Ready.away (p : Ready w x y) (i : IsCoprime 3 w) :
    Local w (A x y) ∧ Local w (B y) ∧ Local w (C x y) := by
  have f := p.first.lift i p.units.1
  have g := p.second.lift i p.units.2
  have t : IsCoprime 2 w := ⟨-(w/2),1,by have := p.odd;omega⟩
  refine ⟨by unfold A;rw [sq];exact f.mul f,Local.unscale (s:=2) ?_ t,?_⟩
  · rw [show 2^3*B y= -(4*y*(4*y)) by unfold B;ring]
    exact (g.mul g).neg
  rw [show C x y= -((x+2*y)*(4*y)) by unfold C;ring]
  exact (f.mul g).neg

theorem Ready.seed (p : Ready w x y) (h : w%9=4) : Seed w := by
  obtain ⟨u,v,q,r⟩ := p.align h
  have i : IsCoprime 3 w := ⟨-(w/3),1,by omega⟩
  obtain ⟨a,b,c⟩ := q.away i
  obtain ⟨l,m,o⟩ := residues r
  have f : A u v≠0 := by omega
  have g : B v≠0 := by omega
  have z : C u v≠0 := by omega
  have d : D u v≠0 := by
    intro y
    have e := q.pair.row.cube
    rw [y,zero_pow (by decide : (3:ℕ)≠0)] at e
    exact mul_ne_zero (mul_ne_zero f g) z e
  have j : C u v*D u v<0 := by
    rw [show C u v= -2*D u v by unfold C D;ring]
    nlinarith [sq_pos_of_ne_zero d]
  have ca : IsCoprime (A u v) 3 := by
    obtain ⟨t,e⟩ := l
    exact ⟨1,-3*t,by linear_combination e⟩
  obtain ⟨s,t,e⟩ := ca.mul_right (q.pair.coprime q.odd).1
  exact ⟨_,_,_,_,⟨q.pair.row,⟨s+t,t,t,by linear_combination e+t*q.pair.row.level⟩,d,j⟩,
    by unfold C D;ring,
    ⟨f,(three l).crt a i⟩,⟨g,(three m).crt b i⟩,z,(three o).crt c i⟩

theorem Seed.grid (p : Seed w) (h : w%9=4) (e : n=3*w ∨ n= -(3*w)) :
    Grid n (Full (3*n)) ∧ ∀ bad : Finset ℚ,
      Grid n (fun a b c d => Full (3*n) a b c d ∧ Free bad a c) := by
  obtain ⟨a,b,c,d,m,-,q⟩ := p
  rw [← scale_one] at q ⊢
  have r := q.tripled (dvd_mul_right _ _)
  rcases e with rfl|rfl
  · exact local_grid_of (by omega) m r
  exact local_grid_of (by omega) m.minus (by rw [mul_neg];exact r.minus)

#print axioms Ready.seed
#print axioms Seed.grid

end Seed

section Square

variable {a b c d w x y : ℤ}

theorem four (t : ℤ) (h : 8∣t^2) : 4∣t := by
  obtain ⟨r,e⟩ : 2∣t := Int.prime_two.dvd_of_dvd_pow (dvd_trans (by decide) h)
  obtain ⟨k,l⟩ := h
  have i : 2∣r^2 := ⟨k,by rw [e] at l;nlinarith⟩
  obtain ⟨v,s⟩ := Int.prime_two.dvd_of_dvd_pow i
  exact ⟨v,by linear_combination e+2*s⟩

theorem oriented (p : IsCoprime a b) (r : a%2=1) (e : a*(-8*b)=c^2) :
    ∃ u f y : ℤ, u^2=1 ∧ a=u*f^2 ∧ b= -2*u*y^2 ∧ c= -4*u*f*y := by
  have two : IsCoprime a 2 := ⟨1,-(a/2),by omega⟩
  have i : IsCoprime a (-8*b) := by
    rw [show (-8:ℤ)= -(2^3) by decide]
    exact two.pow_right.neg_right.mul_right p
  obtain ⟨f,u,t⟩ := exists_associated_pow_of_mul_eq_pow' i e
  let z : ℤ := u.val
  have s : z^2=1 := by
    unfold z
    rcases Int.units_eq_one_or u with j|j <;> rw [j] <;> decide
  have l : a=z*f^2 := by change f^2*z=a at t;rw [mul_comm];exact t.symm
  have g : f≠0 := by intro h;rw [l,h] at r;norm_num at r
  obtain ⟨q,k⟩ := (Int.pow_dvd_pow_iff (show (2:ℕ)≠0 by decide) (a:=f) (b:=c)).mp
    (by rw [←e,l];exact ⟨-8*z*b,by ring⟩)
  have m : q^2= -8*z*b := by
    apply mul_left_cancel₀ (pow_ne_zero 2 g)
    rw [l,k] at e
    linear_combination -e
  obtain ⟨v,j⟩ := four q ⟨-z*b,by linear_combination m⟩
  refine ⟨z,f,-z*v,s,l,?_,?_⟩
  · rw [j] at m
    apply mul_left_cancel₀ (show (8:ℤ)≠0 by decide)
    linear_combination z*m+8*(2*z*v^2-b)*s
  linear_combination k+f*j-4*f*v*s

theorem positive (h : w%9=4) (e : x^2-6*y^2= -3*w) : False := by
  have t : (x:ZMod 9)^2-6*y^2=6 := by
    have i : x^2-6*y^2≡6 [ZMOD 9] := by unfold Int.ModEq;omega
    have a := (ZMod.intCast_eq_intCast_iff _ _ _).mpr i
    push_cast at a
    exact a
  exact (show ∀ i j : ZMod 9, i^2-6*j^2≠6 by decide) x y t

#print axioms oriented
#print axioms positive

end Square

section Exact

variable {a b c d w : ℤ}

theorem from_local {z : ℤ} (h : Local (3*w) z) : CubeMod w z := by
  obtain ⟨u,g⟩ := h 1
  rw [pow_one] at g
  exact ⟨u,Int.modEq_of_dvd ((dvd_mul_left w 3).trans g)⟩

theorem bounds (h : w%9=4) (l : a+b+c=3*w) (t : a*(-8*b)=c^2)
    (p : IsCoprime a b) (r : a%2=1) (i : Local (3*w) a) (j : Local (3*w) b) :
    Box w := by
  obtain ⟨u,f,y,e,m,n,g⟩ := oriented p r t
  have norm : (f-2*y)^2-6*y^2=u*(3*w) := by
    rw [←l,m,n,g]
    linear_combination -(f^2-2*y^2-4*f*y)*e
  have sign : u=1 := by
    have z : u=1 ∨ u= -1 := sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using e : u^2=(1:ℤ)^2)
    rcases z with b|b
    · exact b
    rw [b,neg_one_mul] at norm
    exact (positive h (by linarith only [norm] : (f-2*y)^2-6*y^2= -3*w)).elim
  rw [sign,one_mul] at m norm
  rw [sign,mul_one] at n g
  have o : w%2=1 := by
    have z : 2∣a-3*w := ⟨y^2+2*f*y,by linear_combination l-n-g⟩
    omega
  have q : Pair w (f-2*y) y := by
    have s : IsCoprime f y := by
      apply IsCoprime.of_isCoprime_of_dvd_left _
        (show f∣a by rw [m];exact dvd_pow_self _ (by decide))
      exact p.of_isCoprime_of_dvd_right ⟨-2*y,by linear_combination n⟩
    obtain ⟨x,v,b⟩ := s
    exact ⟨norm,x,v+2*x,by linear_combination b⟩
  have fa : IsCoprime f w := (q.coprime o).1.of_isCoprime_of_dvd_left
    ⟨f,by unfold A;ring⟩
  have fb : IsCoprime (4*y) w := (q.coprime o).2.2.of_isCoprime_of_dvd_left
    ⟨-f,by unfold C;ring⟩
  apply Ready.reduce (x:=f-2*y) (y:=y)
  refine ⟨q,o,?_,unsq fb ?_⟩
  · rw [sub_add_cancel]
    apply unsq fa
    rw [←m]
    exact from_local i
  rw [show (4*y)^2=(-2)^3*b by linear_combination 8*n]
  exact (show CubeMod w ((-2)^3) from ⟨-2,.refl _⟩).times (from_local j)

theorem iff_box (h : w%9=4) : Seed w ↔ Box w := by
  constructor
  · rintro ⟨a,b,c,d,r,t,⟨-,i⟩,⟨-,j⟩,-⟩
    have e : a*(-8*b)=c^2 := by
      apply mul_right_cancel₀ (r.row.nz r.dn).2.2
      linear_combination -8*r.row.cube-(4*d^2-2*d*c+c^2)*t
    obtain ⟨x,y,z,k⟩ := r.pr
    have p : IsCoprime a b := by
      refine ⟨x*(1+z*c)-8*z^2*b,y*(1+z*c),?_⟩
      linear_combination (1+z*c)*k+z^2*e
    have l := r.row.level
    rcases show a%2=1 ∨ b%2=1 by
      obtain ⟨v,u,q⟩ := p
      by_contra! d
      obtain ⟨A,i⟩ : 2∣a := by omega
      obtain ⟨B,j⟩ : 2∣b := by omega
      have : 2∣(1:ℤ) := ⟨v*A+u*B,by linear_combination v*i+u*j-q⟩
      omega with g|g
    · exact bounds h l e p g i j
    exact bounds (a:=b) (b:=a) (c:=c) h (by linear_combination l)
      (by linear_combination e) p.symm g j i
  rintro ⟨x,y,-,-,-,-,r⟩
  exact r.seed h

#check iff_box
#print axioms bounds
#print axioms iff_box

end Exact

end Tune

end ThreeCubesResearch.Bridge
