import Dec27PencilSigns
import FormalConjectures.Wikipedia.SumOfThreeCubes

/-! A square test with an explicit bounded alternative, for the original predicate at all levels. -/
namespace ThreeCubesResearch.QuarticPencil
open SumOfThreeCubes

def Row (n U y k s : ℤ) : Prop :=
  n ≠ 0 ∧ n=U*k+y^3 ∧ 0 < U ∧ y ≤ 0 ∧ U ≤ s ∧ 8*n^2 < s ∧ (s-y)^2 ≤ k

def Found (n : ℤ) : Prop :=
  ∃ U y k s, Row n U y k s ∧ IsSquare (value n U y k s)

variable {n a b c : ℤ}

theorem Far.found (hn : n≠0) (h : Far n) : Found n := by
  obtain ⟨x,y,z,h0,hy,hz,hU,hs⟩ := h
  have hn' : n=(x+z)*(x^2-x*z+z^2)+y^3 := by rw [←h0]; ring
  have hx : x+z ≤ x+y-y := by omega
  have he := (criterion hn' hn hU hy hs hx).mp (by
    rw [show x+y-y=x by ring,show x+z+y-(x+y)=z by ring]; exact h0)
  exact ⟨x+z,y,x^2-x*z+z^2,x+y,⟨hn,hn',hU,hy,by omega,hs,he.1⟩,he.2⟩

theorem Found.triple (h : Found n) : IsSumOfThreeCubes n := by
  obtain ⟨U,y,k,s,⟨hn,he,hu,hy,hx,hs,hk⟩,hw⟩ := h
  exact ⟨s-y,y,U+y-s,((criterion he hn hu hy hs (by omega)).mpr ⟨hk,hw⟩).symm⟩

theorem pair (hn : n≠0) (h : a^3+b^3+c^3=n) (hb : b ≤ 0) (hc : c ≤ 0) :
    Near n ∨ Found n := by
  have hf : Near n ∨ Far n := by
    rcases le_total c b with hle|hle
    · exact sorted hn h hb hle
    · exact sorted (a:=a) hn (by linarith only [h]) hc hle
  exact hf.imp_right (Far.found hn)

theorem signed (hn : n≠0) (h : a^3+b^3+c^3=n) :
    Near n ∨ Found n ∨ Found (-n) := by
  have pos : ∀ x y z : ℤ, x^3+y^3+z^3=n → y ≤ 0 → z ≤ 0 →
      Near n ∨ Found n ∨ Found (-n) := by
    intro x y z e hy hz
    exact (pair hn e hy hz).imp_right Or.inl
  have neg : ∀ x y z : ℤ, x^3+y^3+z^3=n → 0 ≤ y → 0 ≤ z →
      Near n ∨ Found n ∨ Found (-n) := by
    intro x y z e hy hz
    rcases pair (a:=-x) (b:=-y) (c:=-z) (neg_ne_zero.mpr hn) (by linarith only [e])
      (by omega) (by omega) with hh|hh
    · exact Or.inl (by simpa using hh.neg)
    · exact Or.inr (Or.inr hh)
  rcases le_total b 0 with hb|hb
  · rcases le_total c 0 with hc|hc
    · exact pos a b c h hb hc
    rcases le_total a 0 with ha|ha
    · exact pos c a b (by linarith only [h]) ha hb
    · exact neg b a c (by linarith only [h]) ha hc
  · rcases le_total 0 c with hc|hc
    · exact neg a b c h hb hc
    rcases le_total 0 a with ha|ha
    · exact neg c a b (by linarith only [h]) ha hb
    · exact pos b a c (by linarith only [h]) ha hc

theorem all_levels (n : ℤ) : IsSumOfThreeCubes n ↔ Near n ∨ Found n ∨ Found (-n) := by
  constructor
  · rintro ⟨a,b,c,h⟩
    by_cases hn : n=0
    · rw [hn]
      exact Or.inl ⟨0,0,0,by norm_num,by norm_num,by norm_num,by norm_num⟩
    exact signed hn h.symm
  · rintro (⟨a,b,c,h,_⟩|h|h)
    · exact ⟨a,b,c,h.symm⟩
    · exact h.triple
    · obtain ⟨x,y,z,hx⟩ := h.triple
      exact ⟨-x,-y,-z,by linarith only [hx]⟩

#print axioms all_levels

end ThreeCubesResearch.QuarticPencil
