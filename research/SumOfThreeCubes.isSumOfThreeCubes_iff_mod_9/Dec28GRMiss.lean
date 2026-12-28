import Dec28GRCriterion
import Dec28GRLift

/-!
A fixed admissible direction where even arbitrarily deep congruences
at all primes dividing 3a do not suffice to force the single Pell mark.
-/

namespace ThreeCubesResearch.GRMiss
open GRLift GRReduce

def m : ℤ := 734869997465554279103941405
def R : ℤ := 255*m^3
def seedU : ℤ := 4921843002050253469847387536400245242893645793793484065552151209165719518964934688278348237920072187250678516946539625250734484043468229828201806767571850709494413076514889275414103724347717541220399980048066543663967584152540746058423229216671582512454861129576713775450867160673901732163306987329528860407696667733860296033179223789910101764773335751258956916678426927614988844143089262935865916772001
def seedB : ℤ := 26905682472148617143347088187685815307969749116923901957057610415784126212668569223142486045236581050429221349527246106632547044502408119666101306484740153192303456411139757118559576265422764997099428942292128715009771602458425270901426168486702608829066312133405595026918626234259909324666097338393687504955484987356351505730707094664800304693304145789074867543135974807368
def seedG : ℤ := 564733
def seedE : ℤ := 425128907363831705456060745428279

theorem hm : 0 < m := by decide +kernel
theorem hm₂ : ¬2∣m := by decide +kernel
theorem hm₃ : ¬3∣m := by decide +kernel

theorem initial_unit : GRLift.Unit m 1 seedU seedB := by
  constructor <;> first | rw [Int.isCoprime_iff_nat_coprime]; decide +kernel | decide +kernel

theorem initial_mark : Mark m 1 seedG seedE := by
  constructor <;> first | rw [Int.isCoprime_iff_nat_coprime]; decide +kernel | decide +kernel

theorem slice : Slice (3*m) m (4*m) R := by
  constructor <;> decide +kernel

theorem irrational : ¬ IsSquare (3*m*R) := by
  rintro ⟨x,hx⟩
  have bad : ∀ y : ZMod 11, (3*m*R:ℤ) ≠ y*y := by decide +kernel
  apply bad x
  rw [hx,Int.cast_mul]

theorem miss : ¬∃ d : ℤ, R-3*m*d^2=4*(3*m) := by
  rintro ⟨d,hd⟩
  have eq : 85*m^2-4=d^2 := by
    apply mul_left_cancel₀ (show (3:ℤ)*m≠0 from (by have := hm; positivity))
    unfold R at hd
    linear_combination hd
  have bad : ∀ y : ZMod 11, (85*m^2-4:ℤ) ≠ y^2 := by decide +kernel
  apply bad d
  rw [eq,Int.cast_pow]

theorem failure (B q : ℤ) : ¬ Data (3*m) m R B q := by
  rintro ⟨u,v,g,d,hu,hv,_,_,_,_,eq,h⟩
  obtain ⟨d,hd,_⟩ := reduce h (slice.window hu hv eq)
  exact miss ⟨d,hd⟩

private theorem parity {x d : ℤ} (h : 85*x^2-d^2=4) : 2∣d-3*x := by
  have test : ∀ a b : ZMod 2, 85*a^2-b^2=4 → b-3*a=0 := by decide
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  push_cast
  have hc := congrArg (fun a : ℤ => (a:ZMod 2)) h
  push_cast at hc
  exact test x d hc

theorem lift_points (k : ℕ) (q : ℤ) (hq : 0<q) :
    ∃ u v g d : ℤ, 1<u ∧ 1<v ∧ k<v ∧ k<g ∧ k<d ∧ q*(3*m)^k∣v ∧
      u^2-3*m*R*v^2=1 ∧ Point (3*m) (3*m) R (243*(3*m)^k) g d ∧
      243*(3*m)^k∣g-1 := by
  have hp := hm
  obtain ⟨_,_,g,e,_,h,hg⟩ := lift hm hm₂ initial_unit initial_mark k
  have eq : 85*(m*g)^2-(9*e)^2=4 := by linear_combination h.pell
  have he := h.he
  have hl : g < 9*e := by
    have h₀ := h.hg
    have h₁ : g ≤ m*g := le_mul_of_one_le_left (by omega) hp
    have h₂ : g^2≤(m*g)^2 := pow_le_pow_left₀ (by omega) h₁ 2
    nlinarith only [h₂,eq,h₀,he]
  obtain ⟨u,v,huv,hv,_,hu,_,hd⟩ := CubicGapPell.large_solution
    (by have := slice.pos;positivity) irrational
    (by positivity : 0<q*(3*m)^k) (max 1 k)
  refine ⟨u,v,g,9*e,by omega,by omega,by omega,hg,by omega,hd,huv,⟨?_,?_,?_⟩,h.level⟩
  · unfold R
    linear_combination 3*m*eq
  · rw [mul_assoc];exact parity eq
  · rw [show g^2-1=(g-1)*(g+1) by ring]
    exact dvd_mul_of_dvd_left h.level _

#print axioms hm₃
#print axioms slice
#print axioms failure
#print axioms lift_points

end ThreeCubesResearch.GRMiss
