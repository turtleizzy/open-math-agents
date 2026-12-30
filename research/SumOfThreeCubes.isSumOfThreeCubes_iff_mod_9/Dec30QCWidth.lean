import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.RingTheory.Int.Basic

/-! A shifted section with an exact ball of width 27 among levels 3k.
The shift coordinates have denominator prime to three on this ball. -/
namespace ThreeCubesResearch.QC

namespace Width

def x (k : ℤ) :=
  244858809566654523*k^5 + 144876993798957299475*k^4 + 29190283081727501122210*k^3 +
    1988368947526086288866130*k^2 + 2584736615292185269087395*k + 801767652234501539670299

def y (k : ℤ) :=
  -244858809566654523*k^5 - 144876993798957299475*k^4 - 29190283081727501122210*k^3 -
    2033522389020074118050130*k^2 - 2569685468127522659359395*k - 801767652234501539670299

def z (k : ℤ) :=
  20100854796826232520*k^4 + 7926557374049708295720*k^3 + 814175406171113313370680*k^2 +
    606350178183686164464600*k

def q (k : ℤ) :=
  -61756357556893545000*k^3 - 12521055167792920486920*k^2 + 243545062074039575402280*k +
    213086312704447291866120

def xShift (u : ℤ) :=
  2203729286099890707*u^5 + 438303863540371716270*u^4 + 29772239645018996865340*u^3 +
    692270502440719400858280*u^2 + 738847343539864890295200*u + 200155874814337374914816

def yShift (u : ℤ) :=
  -2203729286099890707*u^5 - 438303863540371716270*u^4 - 29772239645018996865340*u^3 -
    707321649605382010586280*u^2 - 747209091964677451255200*u - 201270774604312383042816

def zShift (u : ℤ) :=
  60302564390478697560*u^4 + 8006960793237013225800*u^3 + 279358561140681131884320*u^2 +
    250951229563027691224800*u + 52906379354949852309760

def qShift (u : ℤ) :=
  -61756357556893545000*u^3 - 4235441413487867040640*u^2 + 24257520296198117088160*u +
    16446243083449520490240

theorem identity (k : ℤ) : x k^3 + y k^3 + z k^3 = 3*k*(q k)^3 := by
  unfold x y z q
  ring

theorem shift (u : ℤ) :
    x (1+3*u) = 27*xShift u ∧ y (1+3*u) = 27*yShift u ∧
    z (1+3*u) = 27*zShift u ∧ q (1+3*u) = 27*qShift u := by
  unfold x y z q xShift yShift zShift qShift
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem shift_identity (u : ℤ) :
    xShift u^3 + yShift u^3 + zShift u^3 = 3*(1+3*u)*qShift u^3 := by
  have h := identity (1+3*u)
  obtain ⟨hx,hy,hz,hq⟩ := shift u
  rw [hx,hy,hz,hq] at h
  apply mul_left_cancel₀ (show (19683 : ℤ) ≠ 0 by norm_num)
  linear_combination h

def integralAtThree (k : ℤ) : Prop :=
  q k ≠ 0 ∧ ∃ d i j l : ℤ, ¬3∣d ∧
    d*x k = i*q k ∧ d*y k = j*q k ∧ d*z k = l*q k

private theorem first_x (k : ℤ) : 3 ∣ x k - (k^3-1) := by
  refine ⟨81619603188884841*k^5 + 48292331266319099825*k^4 + 9730094360575833707403*k^3 +
      662789649175362096288710*k^2 + 861578871764061756362465*k + 267255884078167179890100, ?_⟩
  unfold x
  ring

private theorem first_q (k : ℤ) : 3 ∣ q k := by
  refine ⟨-20585452518964515000*k^3 - 4173685055930973495640*k^2 + 81181687358013191800760*k +
      71028770901482430622040, ?_⟩
  unfold q
  ring

private theorem pair (u : ℤ) : ¬3 ∣ xShift u + yShift u := by
  have h : 3 ∣ xShift u + yShift u + 1 := by
    refine ⟨-5017049054887536576000*u^2 - 2787249474937520320000*u - 371633263325002709333, ?_⟩
    unfold xShift yShift
    ring
  omega

private theorem shifted_q (u : ℤ) : 3 ∣ qShift u - u*(1-u) := by
  refine ⟨-20585452518964515000*u^3 - 1411813804495955680213*u^2 + 8085840098732705696053*u +
      5482081027816506830080, ?_⟩
  unfold qShift
  ring

private theorem q_unit (u : ℤ) : (¬3 ∣ qShift u) ↔ u % 3 = 2 := by
  have h := shifted_q u
  constructor
  · intro hq
    have hn : ¬3 ∣ u*(1-u) := by omega
    have h0 : ¬3 ∣ u := fun ha => hn (dvd_mul_of_dvd_left ha _)
    have h1 : ¬3 ∣ 1-u := fun ha => hn (dvd_mul_of_dvd_right ha _)
    omega
  · intro hu hq
    have hn : 3 ∣ u*(1-u) := by omega
    rcases Int.prime_three.dvd_or_dvd hn with h0 | h1 <;> omega

private theorem cube (k : ℤ) : 3 ∣ k^3-k := by
  have h : 3 ∣ k ∨ 3 ∣ k-1 ∨ 3 ∣ k+1 := by omega
  rw [show k^3-k = k*(k-1)*(k+1) by ring]
  rcases h with h0 | h1 | h2
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h0 _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 _) _
  · exact dvd_mul_of_dvd_right h2 _

theorem width (k : ℤ) : integralAtThree k ↔ k % 9 = 7 := by
  constructor
  · rintro ⟨_, d, i, j, l, hd, hx, hy, _⟩
    have hdx : 3 ∣ d*x k := by rw [hx]; exact dvd_mul_of_dvd_right (first_q k) _
    have hx3 := (Int.prime_three.dvd_or_dvd hdx).resolve_left hd
    have h₁ := first_x k
    have h₂ := cube k
    obtain ⟨u, rfl⟩ : ∃ u, k = 1 + 3*u := ⟨k/3, by omega⟩
    obtain ⟨ha,hb,_,he⟩ := shift u
    rw [ha, he] at hx
    rw [hb, he] at hy
    have hs : d*(xShift u + yShift u) = (i+j)*qShift u := by
      apply mul_left_cancel₀ (show (27 : ℤ) ≠ 0 by norm_num)
      linear_combination hx + hy
    have hq : ¬3 ∣ qShift u := by
      intro hv
      have hdv : 3 ∣ d*(xShift u + yShift u) := by
        rw [hs]
        exact dvd_mul_of_dvd_right hv _
      exact pair u ((Int.prime_three.dvd_or_dvd hdv).resolve_left hd)
    have hu := (q_unit u).mp hq
    omega
  · intro hk
    obtain ⟨u, rfl⟩ : ∃ u, k = 1 + 3*u := ⟨k/3, by omega⟩
    have hq := (q_unit u).mpr (by omega)
    obtain ⟨ha,hb,hc,he⟩ := shift u
    refine ⟨?_,qShift u,xShift u,yShift u,zShift u,hq,?_,?_,?_⟩
    · rw [he]
      omega
    · rw [ha,he]
      ring
    · rw [hb,he]
      ring
    · rw [hc,he]
      ring

#print axioms identity
#print axioms shift_identity
#print axioms width

end Width

end ThreeCubesResearch.QC
