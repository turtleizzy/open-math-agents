import Dec30AxesSites
import Dec30AxesApart

/-! The two short directions at neighboring sites must agree. -/
namespace ThreeCubesResearch.Axes

open Stride Seven FX.Mesh RootBarrier Block Switch Ladder
variable {n D : ℤ} {p ℓ E B g b : ℕ} {A W : Vec} {T : ℕ → Vec}

variable {x y u v K : ℤ} {X Y Z L : ℕ}

theorem divide_det (c : Contact n D A W B) (a : Lattice A W B x y)
    (d : Lattice A W B u v) : (B:ℤ)∣(x*v-y*u)*coeff A 0 := by
  obtain ⟨r,e⟩ := a
  obtain ⟨s,i⟩ := d
  apply c.edge
  · exact ⟨u*r-x*s,by linear_combination u*e-x*i⟩
  · exact ⟨v*r-y*s,by linear_combination v*e-y*i⟩

theorem small_det (a : |x|≤ K) (e : |y|≤ K) (o : |u|≤ K) (c : |v|≤ K) :
    |x*v-y*u|≤2*K^2 := by
  have k := (abs_nonneg _).trans a
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_mul,two_mul,sq]
  exact add_le_add (mul_le_mul a c (abs_nonneg _) k) (mul_le_mul e o (abs_nonneg _) k)

def short (b : ℕ) := 2*m b-1

structure Thin (A : Vec) (T : ℕ → Vec) (E b X : ℕ) (x y : ℤ) : Prop where
  nz : x≠0 ∨ y≠0
  locus : Plane A T E b X x y
  left : |x|≤(X:ℤ)^(short b)
  right : |y|≤(X:ℤ)^(short b)

def Excellent (A : Vec) (T : ℕ → Vec) (E b X : ℕ) := ∀ x y : ℤ, ¬Thin A T E b X x y

theorem Thin.at_span (f : Fixed n D A E T) (h : Span p ℓ X Y) (a : 0< Y)
    (t : Thin A T E b Y x y) :
    Plane A T E b X x y ∧ |x|≤(↑(p*ℓ:ℕ):ℤ)^(short b)*(X:ℤ)^(short b) ∧
      |y|≤(↑(p*ℓ:ℕ):ℤ)^(short b)*(X:ℤ)^(short b) := by
  have v := Nat.pow_le_pow_left h.top (short b)
  rw [mul_pow] at v
  have m : (Y:ℤ)^(short b)≤(↑(p*ℓ:ℕ):ℤ)^(short b)*(X:ℤ)^(short b) := by exact_mod_cast v
  exact ⟨t.locus.drop f h.pos a h.sub,t.left.trans m,t.right.trans m⟩

theorem direction (c : Contact n D A (atPower T E b X) (X^(depth b)))
    (f : Fixed n D A E T) (pb : 0< b)
    (h : Span p ℓ X Y) (i : Span p ℓ X Z) (a : 0< Y) (d : 0< Z)
    (k : 2*((↑(p*ℓ:ℕ):ℤ)^(short b))^2*|coeff A 0| <(X:ℤ))
    (r : Thin A T E b Y x y) (s : Thin A T E b Z u v) : x*v=y*u := by
  obtain ⟨g,r1,r2⟩ := r.at_span f h a
  obtain ⟨l,s1,s2⟩ := s.at_span f i d
  by_contra bad
  have nz := mul_ne_zero (sub_ne_zero.mpr bad) c.noncube
  have z := Int.le_of_dvd (abs_pos.mpr nz) ((dvd_abs _ _).mpr (divide_det c g l))
  rw [abs_mul,Nat.cast_pow] at z
  have xp := h.pos
  have j := (scales pb)
  have e : short b*2+1≤ depth b := by unfold short depth;omega
  refine (not_lt_of_ge (z.trans (mul_le_mul_of_nonneg_right (small_det r1 r2 s1 s2)
    (abs_nonneg _)))) ?_
  rw [mul_pow,←pow_mul (X:ℤ), show ∀ a d e : ℤ, 2*(a*d)*e=2*a*e*d by intros;ring]
  exact (mul_lt_mul_of_pos_right k (by positivity)).trans_le
    ((pow_succ' (X:ℤ) _).symm.le.trans (pow_le_pow_right₀ (by omega) e))

#print axioms direction

end ThreeCubesResearch.Axes
