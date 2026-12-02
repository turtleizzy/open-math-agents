import HarmonicFailureWindows
import ShortColoredIntervals
import Mathlib.Analysis.SpecificLimits.Normed

/-! Arbitrarily many disjoint equal-sum pairs in a short dyadic interval,
with one color shared by every prime in the pairs. -/
noncomputable section
namespace ThreeCubesResearch.HarmonicFailurePatterns
open Finset Filter DegreeOnePrimeEuler HarmonicFailureWindows
open scoped Classical Topology

theorem room (C k : ℕ) : ∀ᶠ j : ℕ in atTop,C*(j+1)^k≤2^j := by
  let K := C*2^k+1
  have kp : (0:ℝ)<K := by dsimp [K];positivity
  have small := (isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) k (by norm_num : (1:ℝ)<2)).bound
    (by positivity : 0<1/(K:ℝ))
  filter_upwards [small,eventually_ge_atTop 1] with j hj j1
  simp only [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤(j:ℝ)^k),
    abs_of_nonneg (by positivity : (0:ℝ)≤2^j)] at hj
  have realbound : (K:ℝ)*(j:ℝ)^k ≤ (2:ℝ)^j := by
    calc _ ≤ (K:ℝ)*(1/(K:ℝ)*(2:ℝ)^j) := mul_le_mul_of_nonneg_left hj kp.le
         _ = _ := by field_simp
  have natbound : K*j^k≤2^j := by exact_mod_cast realbound
  calc C*(j+1)^k ≤ C*(2*j)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
       _ = (C*2^k)*j^k := by ring
       _ ≤ K*j^k := Nat.mul_le_mul_right _ (Nat.le_succ _)
       _ ≤ _ := natbound

/-- A finite set of unordered pairs. Each pair is disjoint from every other,
and all its members lie in one short interval and have a common color. -/
structure Pairs (E : ℕ → Prop) (M : ℕ) (color : ℕ → Fin M)
    (j width k : ℕ) where
  start : ℕ
  sum : ℕ
  tag : Fin M
  pairs : Finset (Finset ℕ)
  count : k≤pairs.card
  data : ∀ t∈pairs, t.card=2 ∧ (∑p∈t,p)=sum ∧
    ∀p∈t, 2^j<p ∧ p≤2^(j+1) ∧ p.Prime ∧ E p ∧ start≤p ∧ p<start+width ∧ color p=tag
  separate : ∀t∈pairs,∀u∈pairs,t≠u → Disjoint t u

theorem at_window {E : ℕ → Prop} {B M k j : ℕ} (bp : 0<B) (mp : 0<M) (kp : 0<k)
    (color : ℕ → Fin M) (dense : 2^j≤B*(j+1)*(window E j).card)
    (large_width : 128*k*(B*M)^2*(j+1)^2≤2^j) :
    Nonempty (Pairs E M color j (128*k*(B*M)^2*(j+1)^2) k) := by
  let D := B*(j+1)
  let h := 32*D*M*k
  let W := 4*D*M*h
  have dp : 0<D := Nat.mul_pos bp (Nat.zero_lt_succ _)
  have hp : 0<h := by dsimp [h];positivity
  have wp : 0<W := by dsimp [W];positivity
  have width : W=128*k*(B*M)^2*(j+1)^2 := by dsimp [W,h,D];ring
  have large : W≤2^j := width ▸ large_width
  obtain ⟨s,cl,A,sub,count,box⟩ := ShortColoredIntervals.block (window E j) (2^j) D M h dp mp hp
    color (fun p hp => by simpa [pow_succ,mul_comm] using (mem_window.mp hp).2.1) dense large
  have few : 16*D*M*k≤A.card-1 := by
    have nz : 0<D*M*k := by positivity
    change 32*D*M*k≤A.card at count
    rw [show 32*D*M*k=32*(D*M*k) by ring] at count
    rw [show 16*D*M*k=16*(D*M*k) by ring]
    omega
  have enough : 2*W*k≤A.card.choose 2 := by
    rw [Nat.choose_two_right,Nat.le_div_iff_mul_le (by decide : 0<2)]
    calc 2*W*k*2 = h*(16*D*M*k) := by dsimp [W];ring
         _ ≤ A.card*(A.card-1) := Nat.mul_le_mul count few
  obtain ⟨S,F,card,facts,sep⟩ := ShortColoredIntervals.equal_sums A s W k wp
    (fun p hp => ⟨(box p hp).1,(box p hp).2.1⟩) enough
  refine ⟨⟨s,S,cl,F,card,?_,sep⟩⟩
  intro t ht
  obtain ⟨inside,two,sm⟩ := facts t ht
  refine ⟨two,sm,?_⟩
  intro p member
  have hp := inside member
  obtain ⟨lo,hi,pr,ep⟩ := mem_window.mp (sub hp)
  have bb := box p hp
  exact ⟨lo,hi,pr,ep,bb.1,width ▸ bb.2.1,bb.2.2⟩

theorem symmetric_windows {E : ℕ → Prop} {c : ℝ} (cp : 0<c)
    (mass : ∀ᶠ X : ℕ in atTop,c*Real.log (Real.log X)≤exceptionalMass E X) :
    ∃ B : ℕ,0<B ∧ ∀ (M k : ℕ), 0<M → 0<k → ∀color : ℕ → Fin M, ∀ L : ℕ,
    ∃j : ℕ,L≤j ∧ Nonempty (Pairs E M color j (128*k*(B*M)^2*(j+1)^2) k) := by
  obtain ⟨B,bp,win⟩ := dense_windows cp mass
  refine ⟨B,bp,?_⟩
  intro M k mp kp color L
  obtain ⟨j₀,hl⟩ := eventually_atTop.mp (room (128*k*(B*M)^2) 2)
  obtain ⟨j,jl,dense⟩ := win (max j₀ L)
  exact ⟨j,(le_max_right ..).trans jl,at_window bp mp kp color dense (hl j ((le_max_left ..).trans jl))⟩

#print axioms symmetric_windows
end ThreeCubesResearch.HarmonicFailurePatterns
