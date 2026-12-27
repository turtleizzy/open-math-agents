import Dec27IDWeightAbsolute
import Dec27TriCriterion

/-! A single rational norm value with two coefficient divisibility conditions. -/
namespace ThreeCubesResearch.IDWeight
open ThreeFactors NormGrid SumOfThreeCubes

variable {n a b k : ℤ} {A B C : Vec ℤ}

theorem exception {c : ℚ} (h : c^3= -85*(n:ℚ)) : IsSumOfThreeCubes n := by
  obtain ⟨x,hx⟩ := Dec26GU.rat_root (s:=0) (b:= -85*n) (x:=c) (by push_cast; simpa using h)
  subst c
  have e : x^3= -85*n := by exact_mod_cast h
  have h5 : (5:ℤ)∣x := (show Prime (5:ℤ) by norm_num).dvd_of_dvd_pow
    (n:=3) (e ▸ (dvd_mul_of_dvd_left (by decide : (5:ℤ)∣ -85) n))
  have h17 : (17:ℤ)∣x := (show Prime (17:ℤ) by norm_num).dvd_of_dvd_pow
    (n:=3) (e ▸ (dvd_mul_of_dvd_left (by decide : (17:ℤ)∣ -85) n))
  obtain ⟨k,hk⟩ : (85:ℤ)∣x := by omega
  subst x
  refine ⟨738*k,511*k,-812*k,?_⟩
  apply mul_left_cancel₀ (by decide : (85:ℤ)≠0)
  linear_combination e

theorem rat_noncube (hn : ReciprocalPlane.Noncube n) (t : ℚ) : t^3≠(n:ℚ) := by
  intro h
  obtain ⟨x,hx⟩ := Dec26GU.rat_root (s:=0) (b:=n) (x:=t) (by push_cast; simpa using h)
  subst t
  exact hn x (by exact_mod_cast h.symm)

def Bcoef (n a b : ℤ) (A B C : Vec ℤ) := -((triple n A B C).t:ℚ)/(a*b)
def Ccoef (n a b : ℤ) (A B C : Vec ℤ) := (defect n a b A B C:ℚ)/(3*(a*b)^2)

def absoluteTest (n a b : ℤ) (A B C : Vec ℤ) : Prop :=
  ∃ k : ℤ, (triple n A B C).s= -(a*b)*k ∧ (a*b)^3∣n*(triple n A B C).t^3 ∧
    scalar n k (Bcoef n a b A B C) (Ccoef n a b A B C)=10976*(n:ℚ)^2

theorem absolute_forward (h : ThreeFactors.System n a b 1 A B C) :
    absoluteTest n a b A B C := by
  refine ⟨1,h.lin,by simp [h.quad],?_⟩
  simp [scalar,realPart,Bcoef,Ccoef,h.quad,h.balance]
  ring

theorem absolute_reverse (hn : ReciprocalPlane.Noncube n) (ha : Allowed n a) (hb : Allowed n b)
    (hA : a∣N n A) (hB : b∣N n B) (ht : absoluteTest n a b A B C) :
    IsSumOfThreeCubes n := by
  have h0 : n≠0 := by simpa using hn 0
  have ha0 : a≠0 := by have := ha.1;omega
  have hb0 : b≠0 := by have := hb.1;omega
  have ha' : (a:ℚ)≠0 := by exact_mod_cast ha0
  have hb' : (b:ℚ)≠0 := by exact_mod_cast hb0
  obtain ⟨k,hl,⟨m,hm⟩,eq⟩ := ht
  have hi : (n:ℚ)*(Bcoef n a b A B C)^3=↑(-m:ℤ) := by
    have e := congrArg (Int.cast (R:=ℚ)) hm
    unfold Bcoef
    push_cast at *
    field_simp
    linear_combination -e
  obtain ⟨hk,hx,hy⟩ := solve (a:=k) (by exact_mod_cast h0) (rat_noncube hn) ⟨_,hi⟩ eq
  rcases hy with hy|hy
  · have hq : (triple n A B C).t=0 := by simpa [Bcoef,div_eq_zero_iff,ha',hb'] using hx
    have he : defect n a b A B C=0 := by simpa [Ccoef,div_eq_zero_iff,ha',hb'] using hy
    have hs : ThreeFactors.System n a b k A B C := ⟨ha,hb,hA,hB,hl,hq,he⟩
    obtain ⟨x,y,z,h⟩ := hs.decode.2
    rcases hk with rfl|rfl
    · exact ⟨x,y,z,by simpa using h⟩
    exact ⟨-x,-y,-z,by linear_combination -h⟩
  rcases hk with rfl|rfl
  · exact exception (c:=Ccoef n a b A B C) (by simpa using hy)
  apply exception (c:= -Ccoef n a b A B C)
  push_cast at hy
  linear_combination -hy

theorem absolute_criterion (hn : ReciprocalPlane.Noncube n) :
    IsSumOfThreeCubes n ↔
    ∃ a b A B C, Allowed n a ∧ Allowed n b ∧ a∣N n A ∧ b∣N n B ∧ absoluteTest n a b A B C := by
  constructor
  · intro h
    obtain ⟨a,b,A,B,C,hs⟩ := (ThreeFactors.criterion hn).mp h
    exact ⟨a,b,A,B,C,hs.left,hs.right,hs.divA,hs.divB,absolute_forward hs⟩
  rintro ⟨a,b,A,B,C,ha,hb,hA,hB,h⟩
  exact absolute_reverse hn ha hb hA hB h

#print axioms exception
#print axioms absolute_criterion

end ThreeCubesResearch.IDWeight
