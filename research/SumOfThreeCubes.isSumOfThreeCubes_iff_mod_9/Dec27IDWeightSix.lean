import Dec27IDWeightPair

/-! Exact detection using only the absolute norm of the weighted determinant. -/
namespace ThreeCubesResearch.IDWeight
open CycleMatrix ThreeFactors NormGrid
noncomputable section

variable {θ ω u v : ℂ} {n a b k : ℤ} {A B C : Vec ℤ}

def scaled (θ ω u v : ℂ) (a b : ℤ) (A B C : Vec ℤ) :=
  (row θ ω (-1) u v a b A B C).det / (3*((a:ℂ)*b)^2)

def relativeDet (θ ω u v : ℂ) (a b : ℤ) (A B C : Vec ℤ) :=
  scaled θ ω u v a b A B C * scaled (θ*ω) ω u v a b A B C *
    scaled (θ*ω^2) ω u v a b A B C

def absoluteDet (θ : ℂ) (a b : ℤ) (A B C : Vec ℤ) :=
  relativeDet θ zeta upper lower a b A B C * relativeDet θ zeta lower upper a b A B C

theorem scaled_eq (hθ : θ^3=n) (hω : ω^2+ω+1=0)
    (hs : 3*(-1:ℂ)+u+v=6) (hp : (-1:ℂ)*u*v=3)
    (ha : a≠0) (hb : b≠0) (hl : (triple n A B C).s= -(a*b)*k) :
    scaled θ ω u v a b A B C =
      factor (lin ω u v) (lin ω v u) θ k (Bcoef n a b A B C) (Ccoef n a b A B C) := by
  have ha' : (a:ℂ)≠0 := by exact_mod_cast ha
  have hb' : (b:ℂ)≠0 := by exact_mod_cast hb
  unfold scaled factor Bcoef Ccoef lin
  rw [determinant hθ hω hs hp,hl]
  push_cast
  field_simp
  ring

theorem relativeDet_eq (hθ : θ^3=n) (hω : ω^2+ω+1=0)
    (hs : 3*(-1:ℂ)+u+v=6) (hp : (-1:ℂ)*u*v=3)
    (ha : a≠0) (hb : b≠0) (hl : (triple n A B C).s= -(a*b)*k) :
    relativeDet θ ω u v a b A B C =
      part (lin ω u v) (lin ω v u) n k (Bcoef n a b A B C) (Ccoef n a b A B C) := by
  unfold relativeDet
  rw [scaled_eq hθ hω hs hp ha hb hl,
    scaled_eq (CycleMatrix.next hθ hω) hω hs hp ha hb hl,
    scaled_eq (prev hθ hω) hω hs hp ha hb hl]
  exact cubic hθ hω (dual hω hs hp).2 _ _ _

theorem absoluteDet_eq (hθ : θ^3=n) (ha : a≠0) (hb : b≠0)
    (hl : (triple n A B C).s= -(a*b)*k) :
    4*absoluteDet θ a b A B C = ↑(scalar n k (Bcoef n a b A B C) (Ccoef n a b A B C)) := by
  have hs : 3*(-1:ℂ)+lower+upper=6 := by linear_combination sums
  have hp : (-1:ℂ)*lower*upper=3 := by linear_combination product
  unfold absoluteDet
  rw [relativeDet_eq hθ zeta_eq sums product ha hb hl,
    relativeDet_eq hθ zeta_eq hs hp ha hb hl,←mul_assoc]
  exact paired (dual zeta_eq sums product).1 (dual zeta_eq sums product).2 _ _ _ _

theorem determinant_test (hθ : θ^3=n) (ha : a≠0) (hb : b≠0) :
    absoluteTest n a b A B C ↔
    a*b∣(triple n A B C).s ∧ (a*b)^3∣n*(triple n A B C).t^3 ∧
      absoluteDet θ a b A B C=2744*(n:ℂ)^2 := by
  constructor
  · rintro ⟨k,hl,hd,h⟩
    refine ⟨⟨-k,by rw [hl];ring⟩,hd,?_⟩
    have he := absoluteDet_eq hθ ha hb hl
    rw [h] at he; push_cast at he
    linear_combination he/4
  rintro ⟨⟨k,hk⟩,hd,h⟩
  have hl : (triple n A B C).s= -(a*b)*(-k) := by rw [hk,neg_mul_neg]
  refine ⟨-k,hl,hd,?_⟩
  have he := absoluteDet_eq hθ ha hb hl
  rw [h] at he
  have eq : ↑(scalar n (-k:ℤ) (Bcoef n a b A B C) (Ccoef n a b A B C))=10976*(n:ℂ)^2 := by
    linear_combination -he
  exact_mod_cast eq

theorem six_criterion (hn : ReciprocalPlane.Noncube n) (hθ : θ^3=n) :
    SumOfThreeCubes.IsSumOfThreeCubes n ↔
    ∃ a b A B C, Allowed n a ∧ Allowed n b ∧ a∣N n A ∧ b∣N n B ∧
      a*b∣(triple n A B C).s ∧ (a*b)^3∣n*(triple n A B C).t^3 ∧
      absoluteDet θ a b A B C=2744*(n:ℂ)^2 := by
  rw [absolute_criterion hn]
  constructor
  · rintro ⟨a,b,A,B,C,ha,hb,hA,hB,h⟩
    have ha0 : a≠0 := by have := ha.1;omega
    have hb0 : b≠0 := by have := hb.1;omega
    exact ⟨a,b,A,B,C,ha,hb,hA,hB,(determinant_test hθ ha0 hb0).mp h⟩
  rintro ⟨a,b,A,B,C,ha,hb,hA,hB,h⟩
  have ha0 : a≠0 := by have := ha.1;omega
  have hb0 : b≠0 := by have := hb.1;omega
  exact ⟨a,b,A,B,C,ha,hb,hA,hB,(determinant_test hθ ha0 hb0).mpr h⟩

#print axioms absoluteDet_eq
#print axioms six_criterion

end
end ThreeCubesResearch.IDWeight
