import Dec27CRChordGrowth

/-! For every admissible residue, primitive integral third intersections
with two rational inputs of coprime denominators, both bounded below by
a fixed positive multiple of the level. The level varies. -/
namespace ThreeCubesResearch.CubicReturn.Chord

variable {e n m R p q t s u h x y c d : ℤ} {L : Line}

def Line.signed (L : Line) (e : ℤ) : Line :=
  ⟨e*L.a,e*L.b,e*L.c,e*L.x,e*L.y,e*L.z⟩

theorem Line.Hit.sign (v : L.Hit n p q) (he : e=1 ∨ e= -1) :
    (L.signed e).Hit (e*n) p q := by
  dsimp [Hit,signed] at v ⊢
  rcases he with rfl|rfl
  · linear_combination v
  · linear_combination -v

theorem Line.Clears.back (v : (L.signed e).Clears p q t) (he : e=1 ∨ e= -1) :
    L.Clears p q t := by
  obtain ⟨a,b,c⟩ := clears.mp v
  have aux (z : ℤ) (hz : q∣t*p*(e*z)) : q∣t*p*z := by
    rcases he with rfl|rfl <;> simpa using hz
  exact clears.mpr ⟨aux _ a,aux _ b,aux _ c⟩

def Line.Primitive (L : Line) :=
  IsCoprime (L.a+L.x+(L.b+L.y)) (L.c+L.z)

theorem Line.Primitive.sign (v : L.Primitive) (he : e=1 ∨ e= -1) :
    (L.signed e).Primitive := by
  obtain ⟨a,b,hb⟩ := v
  refine ⟨e*a,e*b,?_⟩
  dsimp [signed]
  rcases he with rfl|rfl <;> linear_combination hb

/-- Parameters 1, p/R, q/(R-1) on one affine line at level N. The two
denominators displayed here need not be reduced. The last field bounds
every possible positive clearing denominator for either rational point. -/
structure Return (N C : ℤ) (L : Line) (R p q : ℤ) : Prop where
  ordinary : L.x^3+L.y^3+L.z^3≠0
  primitive : L.Primitive
  coprime : IsCoprime R (R-1)
  first : L.Hit N p R
  second : L.Hit N q (R-1)
  finish : L.Hit N 1 1
  denominators : N < |R| ∧ N < |R-1|
  lower : ∀ t : ℤ, 0<t → L.Clears p R t ∨ L.Clears q (R-1) t → N<C*t

private theorem abs_sign (he : e=1 ∨ e= -1) (R : ℤ) : e*R≤|R| := by
  rcases he with rfl|rfl
  · simpa using le_abs_self R
  · simpa using neg_le_abs R

theorem Frame.result (g : Frame s u h n x y c d m R)
    (hm : IsCoprime R m) (he : e=1 ∨ e= -1) (hs : 0<e*s) (hu : 2≤u)
    (pos : 0<e*n) (hr : e*n<e*R) (hr' : e*n<e*(R-1)) :
    Return (e*n) (3+|cost s u|) ((line n u x y c R).signed e) R (R-3*m) (n+1) := by
  have ar := hr.trans_le (abs_sign he R)
  have ar' := hr'.trans_le (abs_sign he (R-1))
  have nz : n≠0 := right_ne_zero_of_mul pos.ne'
  have rn : R≠0 := abs_pos.mp (pos.trans ar)
  have sn : R-1≠0 := abs_pos.mp (pos.trans ar')
  obtain ⟨last,a,b⟩ := g.hits
  have prim : (line n u x y c R).Primitive := g.primitive_line
  refine ⟨?_,prim.sign he,⟨1,-1,by ring⟩,a.sign he,b.sign he,last.sign he,⟨ar,ar'⟩,?_⟩
  · have v : -n*R*(R-1)≠0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr nz) rn) sn
    have f := g.direction
    dsimp [line,Line.signed]
    rcases he with rfl|rfl
    · simpa using f.trans_ne v
    · intro hz
      apply v
      linear_combination -f-hz
  intro t ht ca
  have nn := abs_nonneg (cost s u)
  rcases ca with ca|ca
  · have bound := (g.first_clear hm).mp (ca.back he)
    have le := Int.le_of_dvd (show 0<3*t by omega) ((abs_dvd ..).mpr bound)
    exact (ar.trans_le le).trans_le (mul_le_mul_of_nonneg_right (by omega) ht.le)
  · have bound := g.second_clear (ca.back he)
    have ns : s≠0 := right_ne_zero_of_mul hs.ne'
    have k : cost s u*t≠0 := by
      have nu : u≠0 := by omega
      have nz := no_unit hu
      unfold cost
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) nu)
        (pow_ne_zero 5 ns)) nz) ht.ne'
    have le := Int.le_of_dvd (abs_pos.mpr k) ((abs_dvd_abs ..).mpr bound)
    rw [abs_mul,abs_of_pos ht] at le
    exact (ar'.trans_le le).trans_le (mul_le_mul_of_nonneg_right (by omega) ht.le)

/-- The modulus, and the constant comparing both denominators with the
level, are fixed before choosing the lower bound on the new level. -/
theorem every_class {M : ℕ} (ha : n%9≠4) (hb : n%9≠5) (hp : 0<M) :
    ∃ C : ℤ, 0<C ∧ ∀ H : ℤ, ∃ N R p q : ℤ, ∃ L : Line,
      H<N ∧ C<N ∧ N ≡ n [ZMOD M] ∧ Return N C L R p q := by
  obtain ⟨e,s,u,a,B,he,hs,hu,_,g⟩ := supply ha hb hp
  let C := 3+|cost s u|
  have hc : 0<C := by unfold C;positivity
  refine ⟨C,hc,?_⟩
  intro H
  obtain ⟨t,x,y,c,d,m,R,f,cp,eq,lt,pos,ar,ar'⟩ := g (max H C) (by omega)
  exact ⟨e*t,R,R-3*m,t+1,(line t u x y c R).signed e,by omega,by omega,eq,
    f.result cp he hs hu (by omega) ar ar'⟩

#print axioms Line.Hit.sign
#print axioms Line.Clears.back
#print axioms Line.Primitive.sign
#print axioms Frame.result
#print axioms every_class

end ThreeCubesResearch.CubicReturn.Chord
