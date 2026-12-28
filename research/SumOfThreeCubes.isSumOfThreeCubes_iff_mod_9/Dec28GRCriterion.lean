import Dec28GRHeight
import Dec28GRReduce
import CubicGapPell

/-!
An exact criterion at every integer level. A single Pell unit and a norm
point satisfying one congruence suffice, with no bound on the regulator.
The unit and norm point can be required arbitrarily large.
-/

namespace ThreeCubesResearch.GRReduce
open SumOfThreeCubes

variable {n M a Y R u v g d x y z : ℤ}

structure Slice (M a Y R : ℤ) : Prop where
  ha : 0<a
  cubic : R=4*Y^3-a^3
  big : 4*M^2<3*a*R

theorem Slice.pos (s : Slice M a Y R) : 0<R := by
  have ha : 0<3*a := by have := s.ha;omega
  exact pos_of_mul_pos_right (lt_of_le_of_lt (by positivity) s.big) ha.le

theorem Slice.parity (s : Slice M a Y R) : 2∣(3*a)^3-R := by
  rw [s.cubic]
  exact ⟨14*a^3-2*Y^3,by ring⟩

theorem Slice.window (s : Slice M a Y R)
    (hu : 1<u) (hv : 1<v) (eq : u^2-3*a*R*v^2=1) :
    Window M (3*a) R u v (3*a*v) := by
  have ha := s.ha
  have hr := s.pos
  have hp : 0<v := by omega
  refine ⟨by omega,hr,hu,hp,by nlinarith,eq,dvd_refl _,?_,s.parity⟩
  have h₀ := mul_lt_mul_of_pos_right s.big (sq_pos_of_pos hp)
  have h₁ : 2*|M| *v<u := by
    by_contra! h
    have h₂ := pow_le_pow_left₀ (by omega : 0≤u) h 2
    rw [mul_pow,mul_pow,sq_abs] at h₂
    linarith only [eq,h₂,h₀]
  have h₂ := mul_le_mul_of_nonneg_right (show 2*|M| *v≤u-1 by omega)
    (by omega : 0≤u+1)
  apply le_of_mul_le_mul_right _ hp
  linarith only [h₂,eq]

theorem Slice.close (s : Slice M a Y R)
    (h : R-3*a*d^2=4*M) (hp : 2∣d-3*a) : IsSumOfThreeCubes M := by
  obtain ⟨x,hx⟩ := hp
  refine ⟨x+a,-x-2*a,Y,?_⟩
  have hd : d=3*a+2*x := by omega
  subst d
  apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
  linear_combination s.cubic-h

/-- One pair of Pell data, with an optional size and divisibility condition. -/
def Data (M a R B q : ℤ) : Prop :=
  ∃ u v g d : ℤ, 1<u ∧ 1<v ∧ B<v ∧ B<g ∧ B<d ∧ q∣v ∧
    u^2-3*a*R*v^2=1 ∧ Point M (3*a) R (3*a*v) g d

theorem Data.close {B q : ℤ} (s : Slice M a Y R) (w : Data M a R B q) :
    IsSumOfThreeCubes M := by
  obtain ⟨u,v,g,d,hu,hv,_,_,_,_,eq,h⟩ := w
  obtain ⟨_,he,hp⟩ := reduce h (s.window hu hv eq)
  exact s.close he hp

/-- The bounded box is the only branch that does not ask for a Pell pair. -/
def Test (n B q : ℤ) : Prop :=
  Small n ∨ ∃ M a Y R : ℤ, (M=n ∨ M= -n) ∧ Slice M a Y R ∧ Data M a R B q

def Supply (n : ℤ) : Prop :=
  Small n ∨ ∃ M a Y R : ℤ, (M=n ∨ M= -n) ∧ Slice M a Y R ∧
    ∀ B q : ℤ, 0<q → Data M a R B q

theorem Test.sound {B q : ℤ} (h : Test n B q) : IsSumOfThreeCubes n := by
  rcases h with ⟨x,y,z,e,_⟩|⟨M,a,Y,R,hs,s,h⟩
  · exact ⟨x,y,z,e⟩
  obtain ⟨x,y,z,e⟩ := h.close s
  rcases hs with h|h
  · exact ⟨x,y,z,h.symm.trans e⟩
  · exact ⟨-x,-y,-z,by linear_combination h-e⟩

theorem Supply.test (h : Supply n) (B q : ℤ) (hq : 0<q) : Test n B q := by
  rcases h with h|⟨M,a,Y,R,hs,s,h⟩
  · exact Or.inl h
  exact Or.inr ⟨M,a,Y,R,hs,s,h B q hq⟩

private theorem supply_pair (hn : n≠0) (hM : M=n ∨ M= -n)
    (eq : M=x^3+y^3+z^3) (hs : x+y<0) (h : 4*M^2<disc x y z) : Supply n := by
  have hm : M≠0 := by omega
  have hnq := nonsquare hm eq h
  let a := -(x+y)
  let R := 4*z^3-a^3
  have hd : disc x y z=3*a*R := by unfold disc R a;ring
  rw [hd] at h hnq
  have s : Slice M a z R := ⟨by unfold a;omega,rfl,h⟩
  refine Or.inr ⟨M,a,z,R,hM,s,?_⟩
  intro B q hq
  have ha := s.ha
  have hr := s.pos
  obtain ⟨u,v,huv,hv',hv,hu,_,hvq⟩ :=
    CubicGapPell.large_solution (by positivity : 0<3*a*R) hnq hq (max 1 B)
  have hB : B<v := by omega
  have hu₀ : 0<u := by omega
  let d := x-y
  have p : Point M (3*a) R (3*a*v) 1 (-|d|) := by
    constructor
    · rw [neg_sq,sq_abs]
      unfold R d a
      linear_combination -4*eq
    · unfold d a
      rcases abs_choice (x-y) with he|he <;> rw [he] <;> omega
    · simp
  have p' := (p.move huv (dvd_refl _) s.parity).abs_pair
  refine ⟨_,_,_,_,by omega,by omega,by omega,?_,?_,hvq,huv,p'⟩
  · apply lt_of_lt_of_le _ (le_abs_self _)
    have : 0≤3*a*v*|d| := by positivity
    rw [mul_neg]
    linarith
  · apply lt_of_lt_of_le _ (neg_le_abs _)
    have h₁ : 0≤u*|d| := by positivity
    have h₂ : v≤R*v := le_mul_of_one_le_left hv.le hr
    rw [mul_neg]
    linarith

theorem supply (h : IsSumOfThreeCubes n) : Supply n := by
  by_cases hn : n=0
  · subst n;exact Or.inl ⟨0,0,0,by norm_num⟩
  rcases small_or_far hn h with h|⟨x,y,z,e,hd⟩
  · exact Or.inl h
  rcases lt_trichotomy (x+y) 0 with hs|hs|hs
  · exact supply_pair hn (Or.inl rfl) e hs hd
  · unfold disc at hd;rw [hs] at hd;nlinarith
  exact supply_pair (x:= -x) (y:= -y) (z:= -z) hn (Or.inr rfl)
    (by linear_combination -e) (by omega) (by unfold disc at *;linarith)

theorem iff_test (B q : ℤ) (hq : 0<q) :
    IsSumOfThreeCubes n ↔ Test n B q :=
  ⟨fun h => (supply h).test B q hq,Test.sound⟩

theorem iff_supply : IsSumOfThreeCubes n ↔ Supply n :=
  ⟨supply,fun h => (h.test 0 1 (by decide)).sound⟩

#print axioms Slice.window
#print axioms Data.close
#print axioms iff_test
#print axioms iff_supply

end ThreeCubesResearch.GRReduce
